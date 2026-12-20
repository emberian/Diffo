import DiffoAdapter

def main : IO Unit := do
  let id := ((← IO.getEnv "DIFFO_MUTANT_ID").bind String.toNat?).getD 0
  Diffo.serveJsonl [] [("AccountTrace.step_spec", (AccountTrace.machine id).handler)]
