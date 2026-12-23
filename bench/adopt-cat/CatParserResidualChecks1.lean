import CatParserResidualChecks
open Wasm2Lean CatParserResidualChecks
namespace CatParserResidualChecks1
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def chunk8 : CatStartupTrace.Snapshot := [(1671216,1), (1671228,0), (1671232,4), (1671240,0), (1671252,4), (1671256,1668176), (1671264,4), (1671268,1669584)]
theorem chunkOK8 : chunk8.all wordOK = true := by kernel_rfl
def chunk9 : CatStartupTrace.Snapshot := [(1671272,1), (1671276,4294967295), (1671288,4294967295), (1671392,0), (1671404,0), (1671416,0), (1671428,0), (1671440,0)]
theorem chunkOK9 : chunk9.all wordOK = true := by kernel_rfl
def chunk10 : CatStartupTrace.Snapshot := [(1671452,0), (1671464,0), (1671476,0), (1671488,0), (1671500,0), (1671512,0), (1671536,0), (1671540,4)]
theorem chunkOK10 : chunk10.all wordOK = true := by kernel_rfl
def chunk11 : CatStartupTrace.Snapshot := [(1671560,0), (1671572,0), (1671576,4), (1671580,0), (1671584,18), (1671588,1624832), (1671700,0), (1671712,0)]
theorem chunkOK11 : chunk11.all wordOK = true := by kernel_rfl
def chunk12 : CatStartupTrace.Snapshot := [(1671724,0), (1671736,0), (1671748,0), (1671760,0), (1671772,0), (1671784,0), (1671796,0), (1671808,0)]
theorem chunkOK12 : chunk12.all wordOK = true := by kernel_rfl
def chunk13 : CatStartupTrace.Snapshot := [(1671820,0), (1671844,0), (1671848,4), (1671868,0), (1671880,0), (1671884,4), (1671888,0), (1671892,42)]
theorem chunkOK13 : chunk13.all wordOK = true := by kernel_rfl
def chunk14 : CatStartupTrace.Snapshot := [(1671896,1624880), (1672008,0), (1672020,0), (1672032,0), (1672044,0), (1672056,0), (1672068,0), (1672080,0)]
theorem chunkOK14 : chunk14.all wordOK = true := by kernel_rfl
def chunk15 : CatStartupTrace.Snapshot := [(1672092,0), (1672104,0), (1672116,0), (1672128,0), (1672152,0), (1672156,4), (1672176,0), (1672188,0)]
theorem chunkOK15 : chunk15.all wordOK = true := by kernel_rfl
end CatParserResidualChecks1
