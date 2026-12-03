"""Two-color block Gibbs updates for every tile of the periodic lattice."""
import jax
import jax.numpy as jnp
import numpy as np

from blind_sampler import sign_planes


def packed(planes):
    word = sum((p > 0).astype(jnp.uint8) << i for i,p in enumerate(planes))
    return tuple(word[...,r::2,c::2] for r,c in ((0,0),(0,1),(1,0),(1,1)))


def unpack(parts):
    row = [jnp.stack(parts[i:i+2], axis=-1).reshape(*parts[i].shape[:-1], -1) for i in (0,2)]
    word = jnp.stack(row, axis=-2).reshape(*row[0].shape[:-2], -1, row[0].shape[-1])
    return tuple((2*((word >> i) & 1).astype(jnp.int8)-1) for i in range(4))


def full_sweep(bonds, search):
    signs = sign_planes(bonds)
    m = signs.shape[1]
    if m % 2 or signs.shape[2] != m:
        raise ValueError("Expected square, even-sided periodic tile lattice.")
    sign_code = sum((s > 0).astype(np.int32) << i for i,s in enumerate(signs))
    kinds = [jnp.asarray(sign_code[r::2,c::2]) for r in range(2) for c in range(2)]

    def sweep(parts, draws, cdf):
        cells = list(parts)
        for k in (0,3,1,2):  # two independent sublattices per colour
            r,c = divmod(k,2)
            across, vertical = cells[2*r+1-c], cells[2*(1-r)+c]
            left, right = (across,jnp.roll(across,-1,-1)) if c else (jnp.roll(across,1,-1),across)
            up, down = (vertical,jnp.roll(vertical,-1,-2)) if r else (jnp.roll(vertical,1,-2),vertical)
            exterior = ((left >> 1 & 1) | (up >> 2 & 1) << 1 | (right & 1) << 2 |
                        (up >> 3 & 1) << 3 | (left >> 3 & 1) << 4 | (down & 1) << 5 |
                        (right >> 2 & 1) << 6 | (down >> 1 & 1) << 7).astype(jnp.int32)
            if search == "binary":
                code = jnp.zeros(exterior.shape, dtype=jnp.int32)
                for step in (8,4,2,1):
                    threshold = cdf[kinds[k],exterior,code+step-1]
                    code += step*(draws[k] >= threshold).astype(jnp.int32)
            else:
                code = jnp.sum(draws[k,...,None] >= cdf[kinds[k],exterior], axis=-1, dtype=jnp.int32)
            cells[k] = code.astype(jnp.uint8)
        return tuple(cells)
    return sweep


def full_trajectory(bonds, tags, steps, search):
    sweep = full_sweep(bonds, search)
    half = bonds[0].shape[0]//4

    def advance(state, key, cdf):
        key, noise = jax.random.split(key)
        draws = jax.random.bits(noise,(4,half,half),dtype=jnp.uint64) >> 11
        return sweep(state,draws,cdf),key

    def run(planes, keys, unused, cdf):
        def step(carry, _):
            state,keys = jax.vmap(advance,in_axes=(0,0,None))(*carry,cdf)
            values = [2*(state[2*(r%2)+c%2][:,r//2,c//2] & 1).astype(jnp.int8)-1 for r,c in tags]
            return (state,keys), jnp.stack(values,axis=-1)
        (state,keys),trace = jax.lax.scan(step,(packed(planes),keys),None,length=steps)
        return (unpack(state),keys),trace
    return jax.jit(run)
