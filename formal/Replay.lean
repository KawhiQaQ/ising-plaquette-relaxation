import LeanChecker
open Lean
unsafe def checkPlaquetteDeclarations : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{module := `Mathlib}] {} fun base => do
    withImportModules #[{module := `PlaquetteGap}] {} fun project => do
      let mut declarations := {}
      for (n, ci) in project.constants.map₁.toList do
        unless base.contains n do
          declarations := declarations.insert n ci
      let required := [`PlaquetteGap.Ising.paper_theorem, `PlaquetteGap.Ising.parity_targeted_refresh,
        `PlaquetteGap.Ising.parity_targeted_sweep, `PlaquetteGap.Ising.missed_even_refresh,
        `PlaquetteGap.Ising.missed_even_sweep, `PlaquetteGap.Ising.checkerboard_mixed_kernel,
        `PlaquetteGap.forward_reverse_rayleigh]
      for n in required do
        unless declarations.contains n do throw (IO.userError s!"Missing declaration {n}")
      let verified ← base.toKernelEnv.replay declarations
      for n in required do
        unless verified.constants.map₁.contains n || verified.constants.map₂.contains n do
          throw (IO.userError s!"Declaration absent after replay: {n}")
      IO.println s!"Kernel replay passed for {declarations.size} declarations above the pinned Mathlib environment, including the paper theorem, parity-targeted refresh, and the missed-tile bounds."
#eval checkPlaquetteDeclarations
