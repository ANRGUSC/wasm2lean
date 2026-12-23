import CatParserResidualChecks
open Wasm2Lean CatParserResidualChecks
namespace CatParserResidualChecks3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def chunk24 : CatStartupTrace.Snapshot := [(1673276,0), (1673288,0), (1673300,0), (1673312,0), (1673324,0), (1673336,0), (1673348,0), (1673360,0)]
theorem chunkOK24 : chunk24.all wordOK = true := by kernel_rfl
def chunk25 : CatStartupTrace.Snapshot := [(1673384,0), (1673388,4), (1673408,0), (1673420,0), (1673424,4), (1673428,0), (1673432,17), (1673436,1669776)]
theorem chunkOK25 : chunk25.all wordOK = true := by kernel_rfl
def chunk26 : CatStartupTrace.Snapshot := [(1673548,0), (1673560,0), (1673572,0), (1673584,0), (1673596,0), (1673608,0), (1673620,0), (1673632,0)]
theorem chunkOK26 : chunk26.all wordOK = true := by kernel_rfl
def chunk27 : CatStartupTrace.Snapshot := [(1673644,0), (1673656,0), (1673668,0), (1673692,0), (1673696,4), (1673716,0), (1673728,0), (1673732,4)]
theorem chunkOK27 : chunk27.all wordOK = true := by kernel_rfl
def chunk28 : CatStartupTrace.Snapshot := [(1673736,0), (1673740,28), (1673744,1669808), (1673856,0), (1673868,0), (1673880,0), (1673892,0), (1673904,0)]
theorem chunkOK28 : chunk28.all wordOK = true := by kernel_rfl
def chunk29 : CatStartupTrace.Snapshot := [(1673916,0), (1673928,0), (1673940,0), (1673952,0), (1673964,0), (1673976,0), (1674000,0), (1674004,4)]
theorem chunkOK29 : chunk29.all wordOK = true := by kernel_rfl
def chunk30 : CatStartupTrace.Snapshot := [(1674024,0), (1674036,0), (1674040,4), (1674044,0), (1674048,54), (1674052,1669840), (1674164,0), (1674176,0)]
theorem chunkOK30 : chunk30.all wordOK = true := by kernel_rfl
def chunk31 : CatStartupTrace.Snapshot := [(1674188,0), (1674200,0), (1674212,0), (1674224,0), (1674236,0), (1674248,0), (1674260,0), (1674272,0)]
theorem chunkOK31 : chunk31.all wordOK = true := by kernel_rfl
end CatParserResidualChecks3
