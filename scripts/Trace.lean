import Lean

-- RULES_AND_CASE

-- Inspect the elaborated theorem statements, without using the proof terms.
-- Imported constants are not traversed. Only local definitions can be rule links.
open Lean in
run_cmd do
  let env ← getEnv
  let names : List Name := [TARGETS]
  for n in names do
    let some root := env.find? n | throwError "missing declaration {n}"
    let mut queue := root.type.getUsedConstants
    let mut visited : NameSet := {}
    let mut hits : Array String := #[]
    while !queue.isEmpty do
      let k := queue.back!
      queue := queue.pop
      if visited.contains k || (env.getModuleIdxFor? k).isSome then continue
      visited := visited.insert k
      if let some (.defnInfo info) := env.find? k then
        hits := hits.push k.toString
        queue := queue ++ info.value.getUsedConstants
    IO.println ("LAWTRACE " ++ n.toString ++ " " ++ String.intercalate " " hits.toList)
