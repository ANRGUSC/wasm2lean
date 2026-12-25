/- Split the exact 2,202-byte command constructor input footprint into
   bytes modeled by the locale/dispatch path, unchanged static bytes,
   and remaining preserved startup bytes. This theorem checks the join;
   it does not assume any component matches the real entry memory. -/
import CatCommandConstructionData
import CatLocaleTailSeed
open Wasm2Lean CatByteTrace
namespace CatCommandSeedParts
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false
def modeled : Snapshot := [(1059404,4,0x63), (1623456,8,0x100000000), (1623476,8,0x200194c60), (1623528,8,0x7f00195d60), (1623540,12,0x59), (1623652,4,0x3), (1623952,12,0x30018ca8000000000), (1624160,20,0x18ca5000008ba0000000000000000000010010), (1624184,4,0x197428), (1624192,4,0xfffffff8), (1624240,4,0x194c78), (1624336,4,0x18cad8), (1624704,3,0x746163), (1624800,4,0x18c908), (1624924,4,0x22), (1624976,8,0x1100196d10), (1625175,5,0x6567617355), (1630560,8,0x4800191dc0), (1631328,12,0x50018cc57fffffffe), (1633024,12,0x65676173752d6e6f6d6d6f63), (1640192,4,0x18e150), (1646112,4,0x0), (1646128,12,0x10018e46000000004), (1657952,8,0x19682000190700), (1657984,4,0x18c8a8), (1658012,4,0x32), (1658064,12,0x2400195fbcfffffffe), (1658288,30,0x73646e652d676e69746e6972706e6f6e2d776f68732d706c65682d746163), (1658336,15,0x7265626d756e2d706c65682d746163), (1658368,12,0x3b00195dfcfffffffe), (1658420,12,0x3500195e39fffffffe), (1658592,12,0x1900195e7bfffffffe), (1658816,22,0x6b6e616c622d657a65657571732d706c65682d746163), (1658848,30,0x736261742d676e69746e6972706e6f6e2d776f68732d706c65682d746163), (1658896,18,0x736261742d776f68732d706c65682d746163), (1658928,25,0x676e69746e6972706e6f6e2d776f68732d706c65682d746163), (1658960,18,0x752d6465726f6e67692d706c65682d746163), (1659452,20,0xb00000001000000000000001200195050), (1659572,20,0x1000000000000000900196830), (1660244,20,0xa00000001000000000000001900195030), (1660656,4,0x24), (1660676,20,0x500000001000000000000001200196890), (1660820,20,0x300000001000000000000001800196870), (1661012,20,0x400000001000000000000001e00194db0), (1661036,20,0x700000001000000000000001600194fc0), (1661132,20,0x200000000000000000000000c0018eb00), (1661276,20,0x800000001000000000000001e00194fe0), (1661396,20,0x600000001000000000000000f00194de0), (1661684,20,0x900000001000000000000001200195010), (1661708,20,0x200000001000000000000001100196850), (1661804,20,0x100000001000000000000000900196840), (1662324,12,0x3a781e7235292b68252cff64), (1662341,32,0x30240a2d353631574f68256c1d77ff032b755f3e120e2c21785c61100eff7536), (1662373,8,0x6f0317014d547e0b), (1662389,8,0x7201482355ff0930), (1662414,16,0xff20ff791fffff5125ffffff33013670), (1662460,32,0x647261646e61747320726f202c297328454c4946206574616e657461636e6f43), (1662492,27,0xa74757074756f20647261646e617473206f74202c7475706e6920), (1662521,32,0x2c2d20736920454c4946206e65687720726f202c454c4946206f6e2068746957), (1662553,21,0x2e7475706e6920647261646e617473206461657220), (1662587,25,0x2e2e2e5d454c49465b202e2e2e5d4e4f4954504f5b20746163), (1662650,18,0x5445762d206f7420746e656c617669757165), (1662696,32,0x766f202c73656e696c2074757074756f207974706d656e6f6e207265626d756e), (1662728,10,0x6e2d2073656469727265), (1662772,17,0x45762d206f7420746e656c617669757165), (1662811,29,0x656e696c206863616520666f20646e6520746120242079616c70736964), (1662859,23,0x73656e696c2074757074756f206c6c61207265626d756e), (1662908,32,0x6c2074757074756f207974706d65206465746165706572207373657270707573), (1662940,4,0x73656e69), (1662978,17,0x54762d206f7420746e656c617669757165), (1663017,28,0x495e2074612073726574636172616863204241542079616c70736964), (1663074,32,0x6f6620747065637865202c6e6f697461746f6e202d4d20646e61205e20657375), (1663106,22,0x29745c282042415420646e6120296e5c2820464c2072), (1663150,9,0x296465726f6e676928), (1663488,12,0x1200195ebafffffffe), (1663712,12,0x2a00195ee8fffffffe), (1663936,12,0x1100195f34fffffffe), (1664160,12,0x1d00195f5bfffffffe), (1664384,12,0x1700195f8bfffffffe), (1665056,4,0x18cb80), (1665072,9,0x74756f62612d746163), (1665088,9,0x65676173752d746163), (1665104,17,0x6c6c612d776f68732d706c65682d746163), (1665136,24,0x6b6e616c626e6f6e2d7265626d756e2d706c65682d746163), (1665168,18,0x73646e652d776f68732d706c65682d746163), (1665200,12,0x1100196002fffffffe), (1665424,12,0x1c00196029fffffffe), (1665648,12,0x3600196062fffffffe), (1665872,12,0x9001960aefffffffe), (1666320,4,0x0), (1666336,12,0x200194e0000000004), (1666368,4,0x0), (1666384,12,0x100194ee000000004), (1666416,4,0x0), (1666432,12,0x10019620000000004), (1666464,4,0x0), (1666480,12,0x1001962e000000004), (1666512,4,0x0), (1666528,12,0x1001963c000000004), (1666560,4,0x0), (1666576,12,0x1001964a000000004), (1666608,4,0x0), (1666624,12,0x10019658000000004), (1666656,4,0x0), (1666672,12,0x100194cd000000004), (1666704,4,0x0), (1666720,12,0x1001968b000000004), (1666752,4,0x0), (1666768,12,0x10019699000000004), (1666800,4,0x0), (1666816,12,0x100196a7000000004), (1666848,4,0x0), (1666864,12,0x100196b5000000004), (1670016,8,0x0), (1670028,4,0x0), (1670048,8,0x0), (1670272,8,0x0), (1670304,4,0x0), (1670309,3,0x0), (1670324,8,0x0), (1670336,4,0x0), (1670356,8,0x0), (1670580,8,0x0), (1670612,4,0x0), (1670617,3,0x0), (1670632,8,0x0), (1670644,4,0x0), (1670664,8,0x0), (1670888,8,0x0), (1670912,4,0x0), (1670920,4,0x0), (1670925,15,0x0)]
def static : Snapshot := [(1049467,4,0xc00a01), (1058577,14,0xa0a7d65676173757b203a0bc0), (1111441,3,0x746163), (1111469,32,0x2d776f68732d706c65682d74616374756f62612d74616365676173752d746163), (1111501,32,0x682d7461636b6e616c626e6f6e2d7265626d756e2d706c65682d7461636c6c61), (1111533,32,0x6c65682d74616373646e652d676e69746e6972706e6f6e2d776f68732d706c65), (1111565,32,0x65682d7461637265626d756e2d706c65682d74616373646e652d776f68732d70), (1111597,32,0x6f6e2d776f68732d706c65682d7461636b6e616c622d657a65657571732d706c), (1111629,32,0x736261742d776f68732d706c65682d746163736261742d676e69746e6972706e), (1111661,32,0x6c65682d746163676e69746e6972706e6f6e2d776f68732d706c65682d746163), (1111693,11,0x752d6465726f6e67692d70), (1113243,32,0x4f435f4543524f464543524f465f524f4c4f43494c43524f4c4f435f4f4e7d7b), (1113275,32,0x6f62617b7d706c65682d65726f6665627b65676173752d6e6f6d6d6f63524f4c), (1113307,17,0xa7d656e696c77656e2d687469772d7475), (1113336,4,0x10e), (1113364,22,0x7d706c65682d72657466617b7d736772612d6c6c617b)]
def residual : Snapshot := [(980585,3,0x0), (980591,1,0x0), (981348,8,0x0), (981360,4,0x0), (981368,8,0x0), (981380,4,0x0), (981592,8,0x0), (981604,8,0x0), (981628,4,0x0), (981636,4,0x0), (981641,3,0x0), (981724,8,0x0), (981848,8,0x0), (981860,8,0x0), (981884,8,0x0), (981896,8,0x0), (981908,8,0x0), (981920,8,0x0), (981932,8,0x0), (981956,8,0x0), (981968,8,0x0), (982000,4,0x0), (982008,4,0x0), (982024,4,0x0), (982040,4,0x0), (982048,4,0x0), (982056,4,0x0), (982065,3,0x0), (1623408,4,0x10d), (1623420,1,0x0), (1623428,9,0x3000000010018caa0), (1623660,4,0x18c7d0), (1623728,1,0x0), (1623964,1,0x0), (1624016,4,0x0), (1624720,3,0x746163), (1624740,8,0x30018ca90)]

theorem assemble (m : Mem) (h1 : Models m modeled.get) (h2 : Models m static.get)
    (h3 : Models m residual.get) : Models m CatCommandConstructionData.snapshot0.get := by
  have h := CatLocaleTailSeed.appendModels m (modeled ++ static) residual
    (CatLocaleTailSeed.appendModels m modeled static h1 h2) h3
  unfold CatCommandConstructionData.snapshot0 CatCommandConstructionPaths.snapshot0
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 980585 3 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 980591 1 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981348 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981360 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981368 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981380 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981592 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981604 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981628 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981636 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981641 3 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981724 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981848 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981860 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981884 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981896 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981908 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981920 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981932 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981956 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 981968 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 982000 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 982008 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 982024 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 982040 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 982048 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 982056 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 982065 3 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1049467 4 0xc00a01 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1058577 14 0xa0a7d65676173757b203a0bc0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1059404 4 0x63 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1111441 3 0x746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1111469 235 0x752d6465726f6e67692d706c65682d746163676e69746e6972706e6f6e2d776f68732d706c65682d746163736261742d776f68732d706c65682d746163736261742d676e69746e6972706e6f6e2d776f68732d706c65682d7461636b6e616c622d657a65657571732d706c65682d7461637265626d756e2d706c65682d74616373646e652d776f68732d706c65682d74616373646e652d676e69746e6972706e6f6e2d776f68732d706c65682d7461636b6e616c626e6f6e2d7265626d756e2d706c65682d7461636c6c612d776f68732d706c65682d74616374756f62612d74616365676173752d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1113243 81 0xa7d656e696c77656e2d687469772d74756f62617b7d706c65682d65726f6665627b65676173752d6e6f6d6d6f63524f4c4f435f4543524f464543524f465f524f4c4f43494c43524f4c4f435f4f4e7d7b (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1113336 4 0x10e (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1113364 22 0x7d706c65682d72657466617b7d736772612d6c6c617b (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623408 4 0x10d (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623420 1 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623428 9 0x3000000010018caa0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623456 8 0x100000000 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623476 8 0x200194c60 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623528 8 0x7f00195d60 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623540 12 0x59 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623652 4 0x3 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623660 4 0x18c7d0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623728 1 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1623952 13 0x30018ca8000000000 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624016 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624160 20 0x18ca5000008ba0000000000000000000010010 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624184 4 0x197428 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624192 4 0xfffffff8 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624240 4 0x194c78 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624336 4 0x18cad8 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624704 3 0x746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624720 3 0x746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624740 8 0x30018ca90 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624800 4 0x18c908 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624924 4 0x22 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1624976 8 0x1100196d10 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1625175 5 0x6567617355 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1630560 8 0x4800191dc0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1631328 12 0x50018cc57fffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1633024 12 0x65676173752d6e6f6d6d6f63 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1640192 4 0x18e150 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1646112 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1646128 12 0x10018e46000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1657952 8 0x19682000190700 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1657984 4 0x18c8a8 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658012 4 0x32 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658064 12 0x2400195fbcfffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658288 30 0x73646e652d676e69746e6972706e6f6e2d776f68732d706c65682d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658336 15 0x7265626d756e2d706c65682d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658368 12 0x3b00195dfcfffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658420 12 0x3500195e39fffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658592 12 0x1900195e7bfffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658816 22 0x6b6e616c622d657a65657571732d706c65682d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658848 30 0x736261742d676e69746e6972706e6f6e2d776f68732d706c65682d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658896 18 0x736261742d776f68732d706c65682d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658928 25 0x676e69746e6972706e6f6e2d776f68732d706c65682d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1658960 18 0x752d6465726f6e67692d706c65682d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1659452 20 0xb00000001000000000000001200195050 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1659572 20 0x1000000000000000900196830 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1660244 20 0xa00000001000000000000001900195030 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1660656 4 0x24 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1660676 20 0x500000001000000000000001200196890 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1660820 20 0x300000001000000000000001800196870 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1661012 20 0x400000001000000000000001e00194db0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1661036 20 0x700000001000000000000001600194fc0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1661132 20 0x200000000000000000000000c0018eb00 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1661276 20 0x800000001000000000000001e00194fe0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1661396 20 0x600000001000000000000000f00194de0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1661684 20 0x900000001000000000000001200195010 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1661708 20 0x200000001000000000000001100196850 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1661804 20 0x100000001000000000000000900196840 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662324 12 0x3a781e7235292b68252cff64 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662341 40 0x6f0317014d547e0b30240a2d353631574f68256c1d77ff032b755f3e120e2c21785c61100eff7536 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662389 8 0x7201482355ff0930 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662414 16 0xff20ff791fffff5125ffffff33013670 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662460 59 0xa74757074756f20647261646e617473206f74202c7475706e6920647261646e61747320726f202c297328454c4946206574616e657461636e6f43 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662521 53 0x2e7475706e6920647261646e6174732064616572202c2d20736920454c4946206e65687720726f202c454c4946206f6e2068746957 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662587 25 0x2e2e2e5d454c49465b202e2e2e5d4e4f4954504f5b20746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662650 18 0x5445762d206f7420746e656c617669757165 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662696 42 0x6e2d2073656469727265766f202c73656e696c2074757074756f207974706d656e6f6e207265626d756e (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662772 17 0x45762d206f7420746e656c617669757165 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662811 29 0x656e696c206863616520666f20646e6520746120242079616c70736964 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662859 23 0x73656e696c2074757074756f206c6c61207265626d756e (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662908 36 0x73656e696c2074757074756f207974706d65206465746165706572207373657270707573 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1662978 17 0x54762d206f7420746e656c617669757165 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1663017 28 0x495e2074612073726574636172616863204241542079616c70736964 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1663074 54 0x29745c282042415420646e6120296e5c2820464c20726f6620747065637865202c6e6f697461746f6e202d4d20646e61205e20657375 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1663150 9 0x296465726f6e676928 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1663488 12 0x1200195ebafffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1663712 12 0x2a00195ee8fffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1663936 12 0x1100195f34fffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1664160 12 0x1d00195f5bfffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1664384 12 0x1700195f8bfffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1665056 4 0x18cb80 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1665072 9 0x74756f62612d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1665088 9 0x65676173752d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1665104 17 0x6c6c612d776f68732d706c65682d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1665136 24 0x6b6e616c626e6f6e2d7265626d756e2d706c65682d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1665168 18 0x73646e652d776f68732d706c65682d746163 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1665200 12 0x1100196002fffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1665424 12 0x1c00196029fffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1665648 12 0x3600196062fffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1665872 12 0x9001960aefffffffe (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666320 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666336 12 0x200194e0000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666368 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666384 12 0x100194ee000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666416 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666432 12 0x10019620000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666464 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666480 12 0x1001962e000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666512 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666528 12 0x1001963c000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666560 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666576 12 0x1001964a000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666608 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666624 12 0x10019658000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666656 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666672 12 0x100194cd000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666704 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666720 12 0x1001968b000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666752 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666768 12 0x10019699000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666800 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666816 12 0x100196a7000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666848 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1666864 12 0x100196b5000000004 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670016 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670028 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670048 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670272 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670304 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670309 3 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670324 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670336 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670356 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670580 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670612 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670617 3 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670632 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670644 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670664 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670888 8 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670912 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670920 4 0x0 (by kernel_rfl)
  apply CatLocale660Seed.consModel
  · exact CatLocale660Seed.modelRange h 1670925 15 0x0 (by kernel_rfl)
  intro a v h
  contradiction
#print axioms assemble
end CatCommandSeedParts
