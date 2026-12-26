import CatParserResidualChecks
open Wasm2Lean CatParserResidualChecks
namespace CatParserResidualChecks4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def chunk32 : CatStartupTrace.Snapshot := [(1674284,0), (1674308,0), (1674312,4), (1674332,0), (1674344,0), (1674348,4), (1674352,0), (1674356,9)]
theorem chunkOK32 : chunk32.all wordOK = true := by kernel_rfl
def chunk33 : CatStartupTrace.Snapshot := [(1674360,1668256)]
theorem chunkOK33 : chunk33.all wordOK = true := by kernel_rfl

end CatParserResidualChecks4
