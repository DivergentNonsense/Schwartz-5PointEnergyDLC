import FivePointMonotone

def main (args : List String) : IO Unit := do
  match args with
  | [file] => FivePointMonotone.replayPayload (← IO.FS.readFile file)
  | _ => throw (IO.userError "expected one replay payload")
