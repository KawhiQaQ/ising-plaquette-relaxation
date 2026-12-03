"""JAX CPU/CUDA implementation of one chronological black-white-tile pass."""
from itertools import product

import jax
import jax.numpy as jnp
import numpy as np

jax.config.update("jax_enable_x64", True)
LEVELS = 1 << 53
MODES = {
    "site_only": (),
    "target_even": ((0, 0), (0, 1)),
    "miss_one": ((0, 0), (1, 0)),
}


def faces(lattice):
    """Four (replica, tile row, tile column) planes, row-major within each tile."""
    return tuple(lattice[:, r::2, c::2] for r,c in product(range(2),repeat=2))


def thresholds(K, w):
    # Integer thresholds avoid low-precision probabilities on the GPU.
    sums = np.array([-2.,0.,2.])
    p = 1 / (1 + np.exp(-2*(K*sums[:,None] + w*sums[None,:])))
    thresholds_site = np.floor(p * LEVELS).astype(np.uint64)
    bits = np.arange(16)[:,None] >> np.arange(4) & 1
    a,b,c,d = (2*bits-1).T
    exterior = 2*((np.arange(256)[:,None] >> np.arange(8)) & 1)-1
    weak = exterior @ np.stack([a,a,b,b,c,c,d,d])
    cdfs = []
    for top,bottom in ((1,1),(-1,-1),(-1,1)):
        energy = K*(top*a*b + bottom*c*d + a*c + b*d) + w*weak
        weight = np.exp(energy-energy.max(axis=1,keepdims=True))
        cumulative = np.cumsum(weight/weight.sum(axis=1,keepdims=True),axis=1)
        cdfs.append(np.floor(cumulative[:,:15]*LEVELS).astype(np.uint64))
    return jnp.asarray(thresholds_site), jnp.asarray(np.stack(cdfs))


def sweep_function(L, mode):
    if L < 4 or L % 2:
        raise ValueError("L must be even and at least four")
    m = L//2
    selected = MODES[mode]
    top = np.full((m,m),-1,dtype=np.int8)
    bottom = np.ones((m,m),dtype=np.int8)
    top[0,0], bottom[0,1] = 1,-1
    top, bottom = jnp.array(top),jnp.array(bottom)

    def update_tile(state, row, col, draw, cdf):
        a,b,c,d = state
        up,down = (row-1)%m,(row+1)%m
        left,right = (col-1)%m,(col+1)%m
        boundary = (b[row,left],c[up,col],a[row,right],d[up,col],
                    d[row,left],a[down,col],c[row,right],b[down,col])
        code = sum((value>0).astype(jnp.int32)<<k for k,value in enumerate(boundary))
        kind = 0 if (row,col)==(0,0) else 1 if (row,col)==(0,1) else 2
        candidate = jnp.sum(draw >= cdf[kind,code],dtype=jnp.int32)
        return tuple(plane.at[row,col].set((((candidate>>k)&1)*2-1).astype(jnp.int8))
                     for k,plane in enumerate(state))

    def sweep(state, uniforms, block_uniforms, table, cdf):
        a,b,c,d = state
        def draw(strong, weak, uniform):
            t = table[(strong+2)//2,(weak+2)//2]
            return jnp.where(uniform < t, jnp.int8(1), jnp.int8(-1))
        # Planes a,d are black. Both updates use the previous b,c planes.
        a = draw(top*b+c, jnp.roll(b,1,axis=1)+jnp.roll(c,1,axis=0), uniforms[0])
        d = draw(bottom*c+b, jnp.roll(c,-1,axis=1)+jnp.roll(b,-1,axis=0), uniforms[1])
        b = draw(top*a+d, jnp.roll(a,-1,axis=1)+jnp.roll(d,1,axis=0), uniforms[2])
        c = draw(bottom*d+a, jnp.roll(d,1,axis=1)+jnp.roll(a,-1,axis=0), uniforms[3])
        state = (a,b,c,d)
        for idx,(row,col) in enumerate(selected):
            state = update_tile(state,row,col,block_uniforms[idx],cdf)
        return state
    return sweep


def trajectory(L, mode, steps):
    """Compile one chunk; chain keys continue from the returned carry."""
    sweep = sweep_function(L,mode)
    def step_one(state, key, table, cdf):
        key,site_key,tile_key = jax.random.split(key,3)
        draws = jax.random.bits(site_key,(4,L//2,L//2),dtype=jnp.uint64) >> 11
        tile_draws = jax.random.bits(tile_key,(2,),dtype=jnp.uint64) >> 11
        state = sweep(state,draws,tile_draws,table,cdf)
        return state,key

    def run(state, keys, table, cdf):
        def step(carry, _):
            planes,keys = jax.vmap(step_one,in_axes=(0,0,None,None))(*carry,table,cdf)
            # Sites 0 and 2 of the top row; site 2 belongs to the omitted even tile.
            tags = jnp.stack([planes[0][:,0,0],planes[0][:,0,1]],axis=-1)
            return (planes,keys),tags
        return jax.lax.scan(step,(state,keys),None,length=steps)
    return jax.jit(run)
