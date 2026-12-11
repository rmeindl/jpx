import JPX

private def pointInputs : List (List Nat) :=
  let alphabet := List.range 3
  let pairs := alphabet.flatMap fun a => alphabet.map fun b => [a, b]
  let triples := alphabet.flatMap fun a => pairs.map (a :: ·)
  [[]] ++ alphabet.map (fun a => [a]) ++ pairs ++ triples

private def segmentInputs : List (List (List Nat)) :=
  let alphabet := pointInputs.filter (fun points => points.length ≤ 2)
  [[]] ++ alphabet.map (fun points => [points]) ++
    alphabet.flatMap (fun first => alphabet.map (fun second => [first, second]))

private def encodePoints (points : List Nat) : String :=
  if points.isEmpty then "-" else ",".intercalate (points.map toString)

private def encodeSegments (segments : List (List Nat)) : String :=
  ";".intercalate (segments.map encodePoints)

private def pipeline (items : List Nat) : List Nat :=
  (JPX.Core.transform (fun n => n % 2 == 0) (· + 1) (fun n => [n, n + 3]) items).reverse

private def fixtureLines : List String :=
  let pipelineLines := pointInputs.map fun input =>
    s!"pipeline\t{encodePoints input}\t{encodePoints (pipeline input)}"
  let segmentLines := segmentInputs.flatMap fun input =>
    [s!"merge\t{encodeSegments input}\t{encodeSegments (JPX.Filters.mergeSegments input)}",
     s!"clean\t{encodeSegments input}\t{encodeSegments (JPX.Core.cleanSegments input)}"]
  pipelineLines ++ segmentLines

def main (args : List String) : IO Unit := do
  match args with
  | [output] => IO.FS.writeFile output ("\n".intercalate fixtureLines ++ "\n")
  | _ => throw (IO.userError "Usage: lean --run Fixtures.lean OUTPUT")
