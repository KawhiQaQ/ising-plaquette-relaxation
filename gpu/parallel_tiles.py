"""Two-color parity-targeted updates on the periodic tile lattice."""
import jax
import jax.numpy as jnp
import numpy as np

from blind_sampler import make_sweep, make_trajectory, sign_planes

K, W = 2.4, 0.04


def layout(side, count, seed):
    m = side // 2
    if side % 4 or count % 2 or not 2 <= count <= m*m:
        raise ValueError("Need an even periodic tile lattice and an even positive defect count.")
    rng = np.random.default_rng(seed)
    picked = rng.choice(m*m, count, replace=False)
    rows, cols = np.unravel_index(picked, (m, m))
    h = np.full((side, side), W)
    v = h.copy()
    h[::2, ::2], h[1::2, ::2], v[::2, :] = -K, K, K
    half = count // 2
    h[2*rows[:half], 2*cols[:half]] = K
    h[2*rows[half:]+1, 2*cols[half:]] = -K
    truth = [tuple(map(int, rc)) for rc in zip(rows, cols)]
    return (h, v), truth, (truth[0], truth[half])


def make_parallel_sweep(bonds, selected):
    site_sweep = make_sweep(bonds, ())
    signs = sign_planes(bonds)
    m = signs.shape[1]
    if m % 2:
        raise ValueError("Periodic tile graph requires even side for two colours.")
    pts = np.asarray(selected, dtype=np.int32).reshape(-1, 2)
    groups = []
    for colour in (0, 1):
        indices = np.flatnonzero(pts.sum(axis=1) % 2 == colour).astype(np.int32)
        if indices.size:
            r, c = pts[indices].T
            kind = sum((signs[k, r, c] > 0).astype(np.int32) << k for k in range(4))
            groups.append(tuple(map(jnp.asarray, (indices, r, c, kind))))

    def sweep(state, draws, block_draws, table, cdf):
        a, b, c, d = site_sweep(state, draws, block_draws, table, cdf)
        for indices, row, col, kind in groups:
            # Same-colour tiles share no bonds. The second colour sees the first one's new spins.
            exterior = (b[row,(col-1)%m], c[(row-1)%m,col], a[row,(col+1)%m], d[(row-1)%m,col],
                        d[row,(col-1)%m], a[(row+1)%m,col], c[row,(col+1)%m], b[(row+1)%m,col])
            boundary = sum((x > 0).astype(jnp.int32) << k for k, x in enumerate(exterior))
            code = jnp.sum(block_draws[indices,None] >= cdf[kind,boundary], axis=-1, dtype=jnp.int32)
            a,b,c,d = (plane.at[row,col].set((((code >> k) & 1)*2-1).astype(jnp.int8))
                       for k,plane in enumerate((a,b,c,d)))
        return a,b,c,d
    return sweep


def trajectory(bonds, selected, tags, steps):
    if not selected:
        return make_trajectory(bonds, (), tags, steps)
    m = bonds[0].shape[0] // 2
    sweep = make_parallel_sweep(bonds, selected)

    def advance(state, key, table, cdf):
        key, site_key, block_key = jax.random.split(key, 3)
        draws = jax.random.bits(site_key, (4,m,m), dtype=jnp.uint64) >> 11
        blocks = jax.random.bits(block_key, (len(selected),), dtype=jnp.uint64) >> 11
        return sweep(state, draws, blocks, table, cdf), key

    def run(planes, keys, table, cdf):
        def step(carry, _):
            state, keys = jax.vmap(advance, in_axes=(0,0,None,None))(*carry, table, cdf)
            values = jnp.stack([state[0][:,r,c] for r,c in tags], axis=-1)
            return (state,keys), values
        return jax.lax.scan(step, (planes,keys), None, length=steps)
    return jax.jit(run)
