import CatCommandModeledTransferCore
open Wasm2Lean CatByteTrace CatCommandModeledTransferCore
namespace CatCommandModeledTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
private def chunk0 : S := [(1059404,4,0x63), (1623456,8,0x100000000), (1623476,8,0x200194c60), (1623528,8,0x7f00195d60)]
private theorem project0 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk0.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk0 h (by kernel_rfl)
private def chunk1 : S := [(1623540,12,0x59), (1623652,4,0x3), (1623952,12,0x30018ca8000000000), (1624160,20,0x18ca5000008ba0000000000000000000010010)]
private theorem project1 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk1.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk1 h (by kernel_rfl)
private def chunk2 : S := [(1624184,4,0x197428), (1624192,4,0xfffffff8), (1624240,4,0x194c78), (1624336,4,0x18cad8)]
private theorem project2 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk2.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk2 h (by kernel_rfl)
private def chunk3 : S := [(1624704,3,0x746163), (1624800,4,0x18c908), (1624924,4,0x22), (1624976,8,0x1100196d10)]
private theorem project3 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk3.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk3 h (by kernel_rfl)
private def chunk4 : S := [(1625175,5,0x6567617355), (1630560,8,0x4800191dc0), (1631328,12,0x50018cc57fffffffe), (1633024,12,0x65676173752d6e6f6d6d6f63)]
private theorem project4 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk4.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk4 h (by kernel_rfl)
private def chunk5 : S := [(1640192,4,0x18e150), (1646112,4,0x0), (1646128,12,0x10018e46000000004), (1657952,8,0x19682000190700)]
private theorem project5 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk5.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk5 h (by kernel_rfl)
private def chunk6 : S := [(1657984,4,0x18c8a8), (1658012,4,0x32), (1658064,12,0x2400195fbcfffffffe), (1658288,30,0x73646e652d676e69746e6972706e6f6e2d776f68732d706c65682d746163)]
private theorem project6 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk6.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk6 h (by kernel_rfl)
private def chunk7 : S := [(1658336,15,0x7265626d756e2d706c65682d746163), (1658368,12,0x3b00195dfcfffffffe), (1658420,12,0x3500195e39fffffffe), (1658592,12,0x1900195e7bfffffffe)]
private theorem project7 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk7.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk7 h (by kernel_rfl)
private def chunk8 : S := [(1658816,22,0x6b6e616c622d657a65657571732d706c65682d746163), (1658848,30,0x736261742d676e69746e6972706e6f6e2d776f68732d706c65682d746163), (1658896,18,0x736261742d776f68732d706c65682d746163), (1658928,25,0x676e69746e6972706e6f6e2d776f68732d706c65682d746163)]
private theorem project8 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk8.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk8 h (by kernel_rfl)
private def chunk9 : S := [(1658960,18,0x752d6465726f6e67692d706c65682d746163), (1659452,20,0xb00000001000000000000001200195050), (1659572,20,0x1000000000000000900196830), (1660244,20,0xa00000001000000000000001900195030)]
private theorem project9 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk9.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk9 h (by kernel_rfl)
private def chunk10 : S := [(1660656,4,0x24), (1660676,20,0x500000001000000000000001200196890), (1660820,20,0x300000001000000000000001800196870), (1661012,20,0x400000001000000000000001e00194db0)]
private theorem project10 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk10.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk10 h (by kernel_rfl)
private def chunk11 : S := [(1661036,20,0x700000001000000000000001600194fc0), (1661132,20,0x200000000000000000000000c0018eb00), (1661276,20,0x800000001000000000000001e00194fe0), (1661396,20,0x600000001000000000000000f00194de0)]
private theorem project11 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk11.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk11 h (by kernel_rfl)
private def chunk12 : S := [(1661684,20,0x900000001000000000000001200195010), (1661708,20,0x200000001000000000000001100196850), (1661804,20,0x100000001000000000000000900196840), (1662324,12,0x3a781e7235292b68252cff64)]
private theorem project12 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk12.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk12 h (by kernel_rfl)
private def chunk13 : S := [(1662341,32,0x30240a2d353631574f68256c1d77ff032b755f3e120e2c21785c61100eff7536), (1662373,8,0x6f0317014d547e0b), (1662389,8,0x7201482355ff0930), (1662414,16,0xff20ff791fffff5125ffffff33013670)]
private theorem project13 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk13.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk13 h (by kernel_rfl)
private def chunk14 : S := [(1662460,32,0x647261646e61747320726f202c297328454c4946206574616e657461636e6f43), (1662492,27,0xa74757074756f20647261646e617473206f74202c7475706e6920), (1662521,32,0x2c2d20736920454c4946206e65687720726f202c454c4946206f6e2068746957), (1662553,21,0x2e7475706e6920647261646e617473206461657220)]
private theorem project14 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk14.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk14 h (by kernel_rfl)
private def chunk15 : S := [(1662587,25,0x2e2e2e5d454c49465b202e2e2e5d4e4f4954504f5b20746163), (1662650,18,0x5445762d206f7420746e656c617669757165), (1662696,32,0x766f202c73656e696c2074757074756f207974706d656e6f6e207265626d756e), (1662728,10,0x6e2d2073656469727265)]
private theorem project15 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk15.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk15 h (by kernel_rfl)
private def chunk16 : S := [(1662772,17,0x45762d206f7420746e656c617669757165), (1662811,29,0x656e696c206863616520666f20646e6520746120242079616c70736964), (1662859,23,0x73656e696c2074757074756f206c6c61207265626d756e), (1662908,32,0x6c2074757074756f207974706d65206465746165706572207373657270707573)]
private theorem project16 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk16.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk16 h (by kernel_rfl)
private def chunk17 : S := [(1662940,4,0x73656e69), (1662978,17,0x54762d206f7420746e656c617669757165), (1663017,28,0x495e2074612073726574636172616863204241542079616c70736964), (1663074,32,0x6f6620747065637865202c6e6f697461746f6e202d4d20646e61205e20657375)]
private theorem project17 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk17.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk17 h (by kernel_rfl)
private def chunk18 : S := [(1663106,22,0x29745c282042415420646e6120296e5c2820464c2072), (1663150,9,0x296465726f6e676928), (1663488,12,0x1200195ebafffffffe), (1663712,12,0x2a00195ee8fffffffe)]
private theorem project18 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk18.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk18 h (by kernel_rfl)
private def chunk19 : S := [(1663936,12,0x1100195f34fffffffe), (1664160,12,0x1d00195f5bfffffffe), (1664384,12,0x1700195f8bfffffffe), (1665056,4,0x18cb80)]
private theorem project19 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk19.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk19 h (by kernel_rfl)
private def chunk20 : S := [(1665072,9,0x74756f62612d746163), (1665088,9,0x65676173752d746163), (1665104,17,0x6c6c612d776f68732d706c65682d746163), (1665136,24,0x6b6e616c626e6f6e2d7265626d756e2d706c65682d746163)]
private theorem project20 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk20.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk20 h (by kernel_rfl)
private def chunk21 : S := [(1665168,18,0x73646e652d776f68732d706c65682d746163), (1665200,12,0x1100196002fffffffe), (1665424,12,0x1c00196029fffffffe), (1665648,12,0x3600196062fffffffe)]
private theorem project21 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk21.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk21 h (by kernel_rfl)
private def chunk22 : S := [(1665872,12,0x9001960aefffffffe), (1666320,4,0x0), (1666336,12,0x200194e0000000004), (1666368,4,0x0)]
private theorem project22 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk22.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk22 h (by kernel_rfl)
private def chunk23 : S := [(1666384,12,0x100194ee000000004), (1666416,4,0x0), (1666432,12,0x10019620000000004), (1666464,4,0x0)]
private theorem project23 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk23.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk23 h (by kernel_rfl)
private def chunk24 : S := [(1666480,12,0x1001962e000000004), (1666512,4,0x0), (1666528,12,0x1001963c000000004), (1666560,4,0x0)]
private theorem project24 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk24.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk24 h (by kernel_rfl)
private def chunk25 : S := [(1666576,12,0x1001964a000000004), (1666608,4,0x0), (1666624,12,0x10019658000000004), (1666656,4,0x0)]
private theorem project25 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk25.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk25 h (by kernel_rfl)
private def chunk26 : S := [(1666672,12,0x100194cd000000004), (1666704,4,0x0), (1666720,12,0x1001968b000000004), (1666752,4,0x0)]
private theorem project26 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk26.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk26 h (by kernel_rfl)
private def chunk27 : S := [(1666768,12,0x10019699000000004), (1666800,4,0x0), (1666816,12,0x100196a7000000004), (1666848,4,0x0)]
private theorem project27 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk27.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk27 h (by kernel_rfl)
private def chunk28 : S := [(1666864,12,0x100196b5000000004), (1670016,8,0x0), (1670028,4,0x0), (1670048,8,0x0)]
private theorem project28 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk28.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk28 h (by kernel_rfl)
private def chunk29 : S := [(1670272,8,0x0), (1670304,4,0x0), (1670309,3,0x0), (1670324,8,0x0)]
private theorem project29 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk29.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk29 h (by kernel_rfl)
private def chunk30 : S := [(1670336,4,0x0), (1670356,8,0x0), (1670580,8,0x0), (1670612,4,0x0)]
private theorem project30 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk30.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk30 h (by kernel_rfl)
private def chunk31 : S := [(1670617,3,0x0), (1670632,8,0x0), (1670644,4,0x0), (1670664,8,0x0)]
private theorem project31 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk31.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk31 h (by kernel_rfl)
private def chunk32 : S := [(1670888,8,0x0), (1670912,4,0x0), (1670920,4,0x0), (1670925,15,0x0)]
private theorem project32 (m : Mem) (h : Models m dispatchSeed.get) : Models m chunk32.get :=
  CatLocaleTailSeed.project m dispatchSeed.get chunk32 h (by kernel_rfl)
private theorem projectModel (m : Mem) (h : Models m dispatchSeed.get) : Models m CatCommandSeedParts.modeled.get := by
  exact CatLocaleTailSeed.appendModels m chunk0 _ (project0 m h) (CatLocaleTailSeed.appendModels m chunk1 _ (project1 m h) (CatLocaleTailSeed.appendModels m chunk2 _ (project2 m h) (CatLocaleTailSeed.appendModels m chunk3 _ (project3 m h) (CatLocaleTailSeed.appendModels m chunk4 _ (project4 m h) (CatLocaleTailSeed.appendModels m chunk5 _ (project5 m h) (CatLocaleTailSeed.appendModels m chunk6 _ (project6 m h) (CatLocaleTailSeed.appendModels m chunk7 _ (project7 m h) (CatLocaleTailSeed.appendModels m chunk8 _ (project8 m h) (CatLocaleTailSeed.appendModels m chunk9 _ (project9 m h) (CatLocaleTailSeed.appendModels m chunk10 _ (project10 m h) (CatLocaleTailSeed.appendModels m chunk11 _ (project11 m h) (CatLocaleTailSeed.appendModels m chunk12 _ (project12 m h) (CatLocaleTailSeed.appendModels m chunk13 _ (project13 m h) (CatLocaleTailSeed.appendModels m chunk14 _ (project14 m h) (CatLocaleTailSeed.appendModels m chunk15 _ (project15 m h) (CatLocaleTailSeed.appendModels m chunk16 _ (project16 m h) (CatLocaleTailSeed.appendModels m chunk17 _ (project17 m h) (CatLocaleTailSeed.appendModels m chunk18 _ (project18 m h) (CatLocaleTailSeed.appendModels m chunk19 _ (project19 m h) (CatLocaleTailSeed.appendModels m chunk20 _ (project20 m h) (CatLocaleTailSeed.appendModels m chunk21 _ (project21 m h) (CatLocaleTailSeed.appendModels m chunk22 _ (project22 m h) (CatLocaleTailSeed.appendModels m chunk23 _ (project23 m h) (CatLocaleTailSeed.appendModels m chunk24 _ (project24 m h) (CatLocaleTailSeed.appendModels m chunk25 _ (project25 m h) (CatLocaleTailSeed.appendModels m chunk26 _ (project26 m h) (CatLocaleTailSeed.appendModels m chunk27 _ (project27 m h) (CatLocaleTailSeed.appendModels m chunk28 _ (project28 m h) (CatLocaleTailSeed.appendModels m chunk29 _ (project29 m h) (CatLocaleTailSeed.appendModels m chunk30 _ (project30 m h) (CatLocaleTailSeed.appendModels m chunk31 _ (project31 m h) (project32 m h))))))))))))))))))))))))))))))))
theorem dispatchModel (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size) (hk : Models late45.mem known.get)
    (hr : Models late45.mem CatLocaleTailSeed.residual.get) :
    Models (CatCommand.dispatch (CatLocaleDrop.result ((CatLocaleMid.frames stdin late45).snap 101))) dispatchSeed.get := by
  let fr := CatLocaleMid.frames stdin late45
  have state45 : 1703936 ≤ (fr.snap 45).size ∧ Models (fr.snap 45) seed45.get :=
    ⟨fit, CatLocaleTailSeed.appendModels late45.mem known CatLocaleTailSeed.residual hk hr⟩
  have state46 := state_46 fr state45.1 state45.2
  have state47 := state_47 fr state46.1 state46.2
  have state48 := state_48 fr state47.1 state47.2
  have state49 := state_49 fr state48.1 state48.2
  have state50 := state_50 fr state49.1 state49.2
  have state51 := state_51 fr state50.1 state50.2
  have state52 := state_52 fr state51.1 state51.2
  have state53 := state_53 fr state52.1 state52.2
  have state54 := state_54 fr state53.1 state53.2
  have state55 := state_55 fr state54.1 state54.2
  have state56 := state_56 fr state55.1 state55.2
  have state57 := state_57 fr state56.1 state56.2
  have state58 := state_58 fr state57.1 state57.2
  have state59 := state_59 fr state58.1 state58.2
  have state60 := state_60 fr state59.1 state59.2
  have state61 := state_61 fr state60.1 state60.2
  have state62 := state_62 fr state61.1 state61.2
  have state63 := state_63 fr state62.1 state62.2
  have state64 := state_64 fr state63.1 state63.2
  have state65 := state_65 fr state64.1 state64.2
  have state66 := state_66 fr state65.1 state65.2
  have state67 := state_67 fr state66.1 state66.2
  have state68 := state_68 fr state67.1 state67.2
  have state69 := state_69 fr state68.1 state68.2
  have state70 := state_70 fr state69.1 state69.2
  have state71 := state_71 fr state70.1 state70.2
  have state72 := state_72 fr state71.1 state71.2
  have state73 := state_73 fr state72.1 state72.2
  have state74 := state_74 fr state73.1 state73.2
  have state75 := state_75 fr state74.1 state74.2
  have state76 := state_76 fr state75.1 state75.2
  have state77 := state_77 fr state76.1 state76.2
  have state78 := state_78 fr state77.1 state77.2
  have state79 := state_79 fr state78.1 state78.2
  have state80 := state_80 fr state79.1 state79.2
  have state81 := state_81 fr state80.1 state80.2
  have state82 := state_82 fr state81.1 state81.2
  have state83 := state_83 fr state82.1 state82.2
  have state84 := state_84 fr state83.1 state83.2
  have state85 := state_85 fr state84.1 state84.2
  have state86 := state_86 fr state85.1 state85.2
  have state87 := state_87 fr state86.1 state86.2
  have state88 := state_88 fr state87.1 state87.2
  have state89 := state_89 fr state88.1 state88.2
  have state90 := state_90 fr state89.1 state89.2
  have state91 := state_91 fr state90.1 state90.2
  have state92 := state_92 fr state91.1 state91.2
  have state93 := state_93 fr state92.1 state92.2
  have state94 := state_94 fr state93.1 state93.2
  have state95 := state_95 fr state94.1 state94.2
  have state96 := state_96 fr state95.1 state95.2
  have state97 := state_97 fr state96.1 state96.2
  have state98 := state_98 fr state97.1 state97.2
  have state99 := state_99 fr state98.1 state98.2
  have state100 := state_100 fr state99.1 state99.2
  have state101 := state_101 fr state100.1 state100.2
  have h := dispatch (fr.snap 101) state101.1 state101.2
  exact h

theorem transfer (stdin : List UInt8) (late45 : CatLocale.Room)
    (fit : 1703936 ≤ late45.mem.size)
    (hk : Models late45.mem known.get)
    (hr : Models late45.mem CatLocaleTailSeed.residual.get) :
    Models (CatCommand.dispatch (CatLocaleDrop.result ((CatLocaleMid.frames stdin late45).snap 101))) CatCommandSeedParts.modeled.get :=
  projectModel _ (dispatchModel stdin late45 fit hk hr)
#print axioms dispatchModel
#print axioms transfer
end CatCommandModeledTransfer
