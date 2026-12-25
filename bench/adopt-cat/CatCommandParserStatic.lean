/- Static bytes required by the argument parser and later cleanup but not
   present in the f18 constructor's recorded read/write footprint.
   Derive them at the existing exact startup boundary. -/
import CatLocale660Seed
open Wasm2Lean CatByteTrace CatLocale660Seed
namespace CatCommandParserStatic
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def seed : Snapshot := [(1060228,16,0x380942019dd8a6fe137938170a0ccf21), (1060340,16,0x163a9dac1c64ac87e8b6836f5252c35a), (1060380,8,0x6d00000001), (1060759,1,0x68), (1062892,10,0x706c656820746e697250), (1062980,13,0x6e6f697372657620746e697250), (1063648,8,0x8700000086), (1063688,4,0x8d), (1063712,8,0x9100000090), (1068932,4,0x1), (1090228,5,0x65736c6166), (1111408,12,0x10000000100000000), (1111440,1,0x2d), (1111756,64,0x6c6c612d776f68737265626d756e656c69667465676e69746e6972706e6f6e2d776f68736b6e616c626e6f6e2d7265626d756e6b6e616c622d657a6565757173), (1111820,27,0x736261742d776f687373646e652d776f6873752d6465726f6e6769)]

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
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  apply consModel
  · exact imageChunk stdin _ _ _ (by decide) (by decide) (by kernel_rfl)
  intro a v h
  contradiction

#print axioms models
end CatCommandParserStatic
