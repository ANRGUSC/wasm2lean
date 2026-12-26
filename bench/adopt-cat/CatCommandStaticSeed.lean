/- Exact static-data portion of f18's initial footprint, already present
   before locale construction. Later guest calls must prove their writes
   preserve these bytes. -/
import CatLocale660Seed
open Wasm2Lean CatByteTrace CatLocale660Seed
namespace CatCommandStaticSeed
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def seed : Snapshot := [(1049467,4,0xc00a01), (1058577,14,0xa0a7d65676173757b203a0bc0), (1059404,4,0x63), (1111441,3,0x746163), (1111469,64,0x682d7461636b6e616c626e6f6e2d7265626d756e2d706c65682d7461636c6c612d776f68732d706c65682d74616374756f62612d74616365676173752d746163), (1111533,64,0x65682d7461637265626d756e2d706c65682d74616373646e652d776f68732d706c65682d74616373646e652d676e69746e6972706e6f6e2d776f68732d706c65), (1111597,64,0x736261742d776f68732d706c65682d746163736261742d676e69746e6972706e6f6e2d776f68732d706c65682d7461636b6e616c622d657a65657571732d706c), (1111661,43,0x752d6465726f6e67692d706c65682d746163676e69746e6972706e6f6e2d776f68732d706c65682d746163), (1113243,64,0x6f62617b7d706c65682d65726f6665627b65676173752d6e6f6d6d6f63524f4c4f435f4543524f464543524f465f524f4c4f43494c43524f4c4f435f4f4e7d7b), (1113307,17,0xa7d656e696c77656e2d687469772d7475), (1113336,4,0x10e), (1113364,22,0x7d706c65682d72657466617b7d736772612d6c6c617b)]

theorem models (stdin : List UInt8) : Models (before stdin) seed.get := by
  unfold seed
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  intro a v h
  contradiction
#print axioms models
end CatCommandStaticSeed
