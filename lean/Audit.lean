import Lean
import Charge

/-! Audit every declaration in the imported research modules, including
automatically generated equations and private auxiliaries. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut rows : Array String := #[]
  let mut declarations := 0
  let mut proofs := 0
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let md := env.header.moduleNames[idx.toNat]!
    if !(`Charge).isPrefixOf md then continue
    declarations := declarations + 1
    if let .axiomInfo _ := info then
      throwError "Axiom declared in {md} by {name}"
    if info.isTheorem then proofs := proofs + 1
    let deps ← collectAxioms name
    for d in deps do
      unless allowed.contains d do
        throwError "Unexpected axiom {d} in {name} of {md}"
    let ds := (deps.map Name.toString).qsort (· < ·)
    rows := rows.push s!"{md}\t{info.isTheorem}\t{name}\t{String.intercalate "," ds.toList}"
  if proofs < 200 then throwError "Incomplete imports"
  IO.println s!"checked {declarations} declarations including {proofs} theorems"
  for r in rows.qsort (· < ·) do IO.println r

