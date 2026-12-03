# A single unfrustrated plaquette can slow checkerboard Ising dynamics exponentially

[Paper and abstract](https://kawhiqaq.github.io/ising-plaquette-relaxation/) · [Full text (PDF)](https://kawhiqaq.github.io/ising-plaquette-relaxation/preprint/v1.2/paper.pdf) · [Supplemental Material (PDF)](https://kawhiqaq.github.io/ising-plaquette-relaxation/preprint/v1/supplement.pdf)

In this repository you’ll find the Lean 4 proofs and the code for the exact spectral calculations and CPU and GPU simulations reported in the paper.

On an array of weakly coupled Ising squares, a single exchange of bond signs can remove frustration from two squares at fixed bond histogram. We prove that a single unfrustrated square slows checkerboard relaxation by a factor of order $e^{4K}$, where $K$ is the internal bond strength. The spatial mean of the single-spin integrated autocorrelation times grows as $1+f e^{4K}$ when a fraction $f$ of the squares are unfrustrated. These squares form the unique smallest set on which adding four-spin heat baths removes the barrier. We test the coverage rule on up to $1024^2$ spins.

## Lean proofs

The main theorem is `paper_theorem` in [PlaquetteGap.lean](formal/PlaquetteGap.lean). The [sampling corollaries](formal/PlaquetteGap/SamplingCorollaries.lean) treat a bond-sign exchange and spatially averaged autocorrelation. The [continuous-time](formal/PlaquetteGap/Targeted.lean) and [discrete-time](formal/PlaquetteGap/TargetedSweep.lean) results characterize which tiles must receive a joint update.

With Git, Python 3 and Lean's toolchain manager (elan) installed, run:

```sh
cd formal
lake exe cache get
./verify.sh
lake env lean Replay.lean
```

The project pins Lean and mathlib. The verification script builds the proof and checks the axiom dependencies of ten statements. The last command replays the project's declarations in the Lean kernel above the pinned mathlib environment.

## Exact spectra and CPU sampling

From the repository root, install NumPy and SciPy in a Python environment and run:

```sh
python -m pip install numpy scipy
python numerics/spectra.py
```

This writes two tables in `numerics/results/`. One compares the isolated-tile gap against its analytic value for all 16 signed bond patterns. The other gives the checkerboard gap and integrated autocorrelation times on a periodic 4 × 4 lattice. [scaling.py](numerics/scaling.py) and [density.py](numerics/density.py) run the size and defect-density scans. Both compile the C++17 checkerboard sampler with `clang++`.

## Parity-targeted and all-tile sampling

The JAX kernels use 53-bit integer thresholds for conditional draws. For a CPU example, run these commands from the repository root:

```sh
python -m pip install 'jax[cpu]' numpy
cd gpu
python - <<'PY'
import jax
import numpy as np
from all_tiles import full_trajectory
from blind_sampler import choose_tiles, sampling_tables
from parallel_tiles import K, W, layout, trajectory
from sampler import faces

# Positive and negative bonds have the same counts across these randomized layouts.
L, replicas, steps = 16, 4, 32
bonds, _, tags = layout(L, count=4, seed=7)
selected = choose_tiles(bonds, "automatic", seed=0)
initial = np.ones((replicas, L, L), dtype=np.int8)
keys = jax.random.split(jax.random.key(5), replicas)
tables = sampling_tables(K, W)

for name, run in [
    ("site_only", trajectory(bonds, (), tags, steps)),
    ("target_even", trajectory(bonds, selected, tags, steps)),
    ("all_tiles", full_trajectory(bonds, tags, steps, search="binary")),
]:
    _, spins = run(faces(initial), keys, *tables)
    print(name, spins.shape)  # (sweeps, replicas, tagged spins)
PY
```

The selector reads the bond signs directly. The two-color tile schedules require a periodic lattice side divisible by four. The [fixed-pair sampler](gpu/sampler.py) also implements the missed-tile control. On a CUDA system, install a JAX build compatible with the device and driver to run the same kernels.
