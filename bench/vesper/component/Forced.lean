import Projection
import Core0.Blob

namespace VesperRoute
open Wasm2Lean Wasm2Lean.Decode

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The boundary arguments are the offsets of the section id, payload,
and next section. Their sizes are independently checked against the file. -/
theorem prefix_projects : Projects Core0.file 8 := by
  refine skip (id := 1) (m := 11) (b := 965) ?_ (by decide) (by decide) (by decide) ?_
  · exact Reads.leaf krfl% (fun _ => krfl%)
  refine skip (id := 2) (m := 968) (b := 1938) ?_ (by decide) (by decide) (by decide) ?_
  · exact Reads.leaf krfl% (fun _ => krfl%)
  refine skip (id := 3) (m := 1941) (b := 4742) ?_ (by decide) (by decide) (by decide) ?_
  · exact Reads.leaf krfl% (fun _ => krfl%)
  refine skip (id := 4) (m := 4744) (b := 4751) ?_ (by decide) (by decide) (by decide) ?_
  · exact Reads.leaf krfl% (fun _ => krfl%)
  refine skip (id := 5) (m := 4753) (b := 4760) ?_ (by decide) (by decide) (by decide) ?_
  · exact Reads.leaf krfl% (fun _ => krfl%)
  refine skip (id := 6) (m := 4762) (b := 4779) ?_ (by decide) (by decide) (by decide) ?_
  · exact Reads.leaf krfl% (fun _ => krfl%)
  refine here (m := 4782) (b := 5308) ?_ (by decide) (by decide) ?_
  · exact Reads.leaf krfl% (fun _ => krfl%)
  · exact krfl%

/-- Every successful Wasm2Lean decode of these bytes exposes the actual
    check function at position 8 of the export vector. -/
theorem forced_exports {m : Module} (ok : decode Core0.bytes = some m) :
    m.exports[8]? = some ⟨"vesper:certificate/kernel@0.1.0#check".toUTF8.data.toList.map UInt8.toNat,
      0, 1920⟩ :=
  projected (F := Core0.file) (by decide) krfl% prefix_projects ok

#print axioms forced_exports
end VesperRoute
