import Lean
import Charge

/-! Source locations and elaborated types for the semantic review.
The replay driver adds all independent proof modules in a temporary directory. -/
open Lean Lean.Elab Lean.Elab.Command

set_option maxHeartbeats 0 in
set_option pp.fullNames true in
set_option pp.proofs false in
set_option pp.universes false in
run_cmd liftTermElabM do
  let env ← getEnv
  let mut rows : Array String := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let md := env.header.moduleNames[idx.toNat]!
    if !(`Charge).isPrefixOf md then continue
    let span ← findDeclarationRanges? name
    let lo := span.map (fun s => s.range.pos.line) |>.getD 0
    let hi := span.map (fun s => s.range.endPos.line) |>.getD 0
    let ty := (← Meta.ppExpr info.type).pretty 512
    let ty := (ty.replace "\n" " ").replace "\t" " "
    rows := rows.push s!"{md}\t{lo}\t{hi}\t{info.isTheorem}\t{name}\t{ty}"
  IO.println "module\tstart\tend\tisTheorem\tdeclaration\ttype"
  for r in rows.qsort (· < ·) do IO.println r
