import LeanChecker

/-- Replay the three local modules with the kernel routine used by Lean's checker. -/
unsafe def checkMultiplierModules : IO Unit := do
  for name in [`DilationAverage, `DilationCorrelation, `Question56] do
    replayFromImports name
    IO.println s!"Kernel replay passed for {name}"

#eval checkMultiplierModules
