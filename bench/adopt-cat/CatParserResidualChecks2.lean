import CatParserResidualChecks
open Wasm2Lean CatParserResidualChecks
namespace CatParserResidualChecks2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def chunk16 : CatStartupTrace.Snapshot := [(1672192,4), (1672196,0), (1672200,17), (1672204,1670944), (1672316,0), (1672328,0), (1672340,0), (1672352,0)]
theorem chunkOK16 : chunk16.all wordOK = true := by kernel_rfl
def chunk17 : CatStartupTrace.Snapshot := [(1672364,0), (1672376,0), (1672388,0), (1672400,0), (1672412,0), (1672424,0), (1672436,0), (1672460,0)]
theorem chunkOK17 : chunk17.all wordOK = true := by kernel_rfl
def chunk18 : CatStartupTrace.Snapshot := [(1672464,4), (1672484,0), (1672496,0), (1672500,4), (1672504,0), (1672508,29), (1672512,1670976), (1672624,0)]
theorem chunkOK18 : chunk18.all wordOK = true := by kernel_rfl
def chunk19 : CatStartupTrace.Snapshot := [(1672636,0), (1672648,0), (1672660,0), (1672672,0), (1672684,0), (1672696,0), (1672708,0), (1672720,0)]
theorem chunkOK19 : chunk19.all wordOK = true := by kernel_rfl
def chunk20 : CatStartupTrace.Snapshot := [(1672732,0), (1672744,0), (1672768,0), (1672772,4), (1672792,0), (1672804,0), (1672808,4), (1672812,0)]
theorem chunkOK20 : chunk20.all wordOK = true := by kernel_rfl
def chunk21 : CatStartupTrace.Snapshot := [(1672816,23), (1672820,1669696), (1672932,0), (1672944,0), (1672956,0), (1672968,0), (1672980,0), (1672992,0)]
theorem chunkOK21 : chunk21.all wordOK = true := by kernel_rfl
def chunk22 : CatStartupTrace.Snapshot := [(1673004,0), (1673016,0), (1673028,0), (1673040,0), (1673052,0), (1673076,0), (1673080,4), (1673100,0)]
theorem chunkOK22 : chunk22.all wordOK = true := by kernel_rfl
def chunk23 : CatStartupTrace.Snapshot := [(1673112,0), (1673116,4), (1673120,0), (1673124,36), (1673128,1669728), (1673240,0), (1673252,0), (1673264,0)]
theorem chunkOK23 : chunk23.all wordOK = true := by kernel_rfl
end CatParserResidualChecks2
