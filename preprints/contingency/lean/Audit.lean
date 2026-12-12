import RectangleBath
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Collect the transitive axioms of all local theorem declarations in the proof
modules. Private and compiler-generated theorem declarations are included.
This check is in addition to the individual reports printed during the build. -/

open Lean in
run_cmd do
  let env ← getEnv
  let target : Array Name := #[
    `RectangleBath.Boundary,
    `RectangleBath.Channel,
    `RectangleBath.Coalescence,
    `RectangleBath.Compression,
    `RectangleBath.Entropy,
    `RectangleBath.Fibers,
    `RectangleBath.Intervals,
    `RectangleBath.Local,
    `RectangleBath.Quantile,
    `RectangleBath.Slices,
    `RectangleBath.Spectral,
    `RectangleBath.ThreeRows,
    `RectangleBath.ThreeTables,
    `RectangleBath.TwoRows]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames := #[]
  let modules := env.header.moduleNames
  for n in target do
    let some i := modules.idxOf? n | throwError "missing local module {n}"
    let md := env.header.moduleData[i]!
    let mut count := 0
    for ci in md.constants do
      match ci with
      | .axiomInfo v => throwError "axiom declared in {n}: {v.name}"
      | .thmInfo v =>
        allNames := allNames.push v.name
        count := count + 1
      | _ => pure ()
    if count = 0 then throwError "no theorems found in {n}"
    logInfo m!"{n}: {count} theorem declarations (including generated declarations)"
  let (_, st) := ((allNames.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in st.axioms do
    unless allowed.contains ax do throwError "unexpected transitive axiom: {ax}"
  logInfo m!"PASS. Checked {allNames.size} theorem declarations in {target.size} modules."
  logInfo m!"Transitive axioms: {st.axioms}"
