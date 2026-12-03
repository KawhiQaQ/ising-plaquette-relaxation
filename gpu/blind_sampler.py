"""Four signed edges per tile, a uniform weak coupling, and independently chosen observation sites."""
import jax
import jax.numpy as jnp
import numpy as np

from sampler import LEVELS, thresholds


def bond_table(L, w, planted, K=2.4):
    h = np.full((L, L), w, dtype=float)
    v = h.copy()
    h[::2, ::2], h[1::2, ::2], v[::2, :] = -K, K, K
    (r, c), (s, t) = planted
    h[2*r, 2*c] = K
    h[2*s+1, 2*t] = -K
    return h, v


def sign_planes(bonds):
    h, v = bonds
    return np.sign(np.stack([h[::2, ::2], h[1::2, ::2], v[::2, ::2], v[::2, 1::2]])).astype(np.int8)


def choose_tiles(bonds, mode, seed):
    # The selector receives no planting coordinates or spin trajectories.
    m = bonds[0].shape[0] // 2
    if mode == "automatic":
        indices = np.argwhere(np.prod(sign_planes(bonds), axis=0, dtype=np.int8) > 0)
    elif mode == "random_two":
        flat = np.random.default_rng(seed).choice(m*m, 2, replace=False)
        indices = sorted(zip(*np.unravel_index(flat, (m, m))))
    elif mode == "site_only":
        indices = []
    else:
        raise ValueError(mode)
    return tuple(tuple(map(int, pair)) for pair in indices)


def sampling_tables(K, w):
    site, _ = thresholds(K, w)
    tile_spins = 2*((np.arange(16)[:, None] >> np.arange(4)) & 1)-1
    a,b,c,d = tile_spins.T
    outside = 2*((np.arange(256)[:, None] >> np.arange(8)) & 1)-1
    weak = outside @ np.stack((a,a,b,b,c,c,d,d))
    signed = 2*((np.arange(16)[:, None] >> np.arange(4)) & 1)-1
    internal = signed @ np.stack((a*b,c*d,a*c,b*d))
    logits = K*internal[:, None, :] + w*weak[None, :, :]
    weights = np.exp(logits-logits.max(axis=-1, keepdims=True))
    cdf = (weights/weights.sum(axis=-1, keepdims=True)).cumsum(axis=-1)
    return site, jnp.asarray(np.floor(cdf[:, :, :15]*LEVELS).astype(np.uint64))


def make_sweep(bonds, chosen):
    signs = sign_planes(bonds)
    m = signs.shape[1]
    top, bottom, left, right = map(jnp.asarray, signs)
    positions = [(r, c, sum(int(signs[k, r, c] > 0) << k for k in range(4))) for r, c in chosen]

    def sweep(state, draws, block_draws, table, cdf):
        def heat(strong, weak, noise):
            return jnp.where(noise < table[(strong+2)//2, (weak+2)//2], jnp.int8(1), jnp.int8(-1))

        a,b,c,d = state
        a = heat(top*b+left*c, jnp.roll(b,1,1)+jnp.roll(c,1,0), draws[0])
        d = heat(bottom*c+right*b, jnp.roll(c,-1,1)+jnp.roll(b,-1,0), draws[1])
        b = heat(top*a+right*d, jnp.roll(a,-1,1)+jnp.roll(d,1,0), draws[2])
        c = heat(bottom*d+left*a, jnp.roll(d,1,1)+jnp.roll(a,-1,0), draws[3])
        for i, (r, col, kind) in enumerate(positions):
            exterior = (b[r,(col-1)%m], c[(r-1)%m,col], a[r,(col+1)%m], d[(r-1)%m,col],
                        d[r,(col-1)%m], a[(r+1)%m,col], c[r,(col+1)%m], b[(r+1)%m,col])
            code = sum((spin > 0).astype(jnp.int32) << k for k,spin in enumerate(exterior))
            candidate = jnp.sum(block_draws[i] >= cdf[kind,code], dtype=jnp.int32)
            a,b,c,d = (plane.at[r,col].set((((candidate >> k) & 1)*2-1).astype(jnp.int8))
                       for k,plane in enumerate((a,b,c,d)))
        return a,b,c,d
    return sweep


def energy_sums(planes, signs):
    """Return signed strong-bond and weak-bond sums, each undirected bond counted once."""
    a,b,c,d = planes
    top,bottom,left,right = signs
    axes = (-1, -2)
    strong = (top*a*b+bottom*c*d+left*a*c+right*b*d).sum(axis=axes, dtype=jnp.int32)
    weak = (b*jnp.roll(a,-1,-1)+d*jnp.roll(c,-1,-1)+
            c*jnp.roll(a,-1,-2)+d*jnp.roll(b,-1,-2)).sum(axis=axes, dtype=jnp.int32)
    return strong, weak


def make_trajectory(bonds, chosen, observed_tiles, steps, energy=False):
    m = bonds[0].shape[0] // 2
    sweep = make_sweep(bonds, chosen)
    signs = tuple(map(jnp.asarray, sign_planes(bonds)))

    def run_one(state, key, table, cdf):
        key, site, blocks = jax.random.split(key, 3)
        draws = jax.random.bits(site, (4,m,m), dtype=jnp.uint64) >> 11
        tile_draws = jax.random.bits(blocks, (len(chosen) or 2,), dtype=jnp.uint64) >> 11
        return sweep(state, draws, tile_draws, table, cdf), key

    def run(planes, keys, table, cdf):
        def step(carry, _):
            planes,keys = jax.vmap(run_one, in_axes=(0,0,None,None))(*carry, table, cdf)
            # Only the readout sees the evaluation sites.
            values = [planes[0][:,r,c] for r,c in observed_tiles]
            if energy:
                values.extend(energy_sums(planes, signs))
            return (planes,keys), jnp.stack(values, axis=-1)
        return jax.lax.scan(step, (planes,keys), None, length=steps)
    return jax.jit(run)
