/- Exact initial memory for the locale execution certificate. -/
import CatLocaleMid
import CatLocale660Seed
open Wasm2Lean
namespace CatLocaleInputProof
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false
theorem size (stdin : List UInt8) : (CatLocale660Seed.before stdin).size = 1638400 := by
  rw [CatLocale660Seed.before, CatParseMemory.size44 _ (CatParseActual.fit stdin), CatFormatTimeline.size11]
theorem maximum (stdin : List UInt8) : (CatLocale660Seed.before stdin).maxPages = 65536 := by
  rfl
theorem entry (stdin : List UInt8) (late45 : CatLocale.Room) :
    (CatLocaleMid.frames stdin late45).snap 44 = CatLocale660Seed.before stdin :=
  CatLocaleMid.before660 stdin late45
#print axioms size
#print axioms maximum
#print axioms entry
end CatLocaleInputProof
