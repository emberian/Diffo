import DiffoAdapter

open Diffo Diffo.MutateGen DiffoLeanSvmAdapter

def main (args : List String) : IO Unit := do
  match args with
  | ["--emit-planted"] =>
    IO.println allPlantedJson.pretty
  | ["--autoclassify"] =>
    IO.println autoClassifyReportJson
  | _ =>
    let mutantId? ← activeMutantIdFromEnv
    serveJsonl (buildUnits mutantId?)
