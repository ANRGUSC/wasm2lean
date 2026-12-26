import CatParserResidualChecks
open Wasm2Lean CatParserResidualChecks
namespace CatParserResidualChecks0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def chunk0 : CatStartupTrace.Snapshot := [(982720,0), (982732,0), (982744,0), (982792,0), (982796,4), (982804,0), (982816,0), (982820,4)]
theorem chunkOK0 : chunk0.all wordOK = true := by kernel_rfl
def chunk1 : CatStartupTrace.Snapshot := [(982824,0), (982828,4294967295), (982840,3), (982844,1658992), (982852,112), (982856,1668272), (982876,4294967295), (982900,4294967295)]
theorem chunkOK1 : chunk1.all wordOK = true := by kernel_rfl
def chunk2 : CatStartupTrace.Snapshot := [(982924,25), (982928,1624800), (982936,4294967295), (982948,4294967295), (982960,136), (982964,1669440), (1060380,1), (1060384,109)]
theorem chunkOK2 : chunk2.all wordOK = true := by kernel_rfl
def chunk3 : CatStartupTrace.Snapshot := [(1111408,0), (1111412,1), (1111416,1), (1624796,35), (1624828,35), (1624860,19), (1624876,51), (1624924,35)]
theorem chunkOK3 : chunk3.all wordOK = true := by kernel_rfl
def chunk4 : CatStartupTrace.Snapshot := [(1658988,19), (1659004,51), (1668140,19), (1668156,19), (1668160,1), (1668164,1), (1668172,83), (1668252,19)]
theorem chunkOK4 : chunk4.all wordOK = true := by kernel_rfl
def chunk5 : CatStartupTrace.Snapshot := [(1668268,131), (1668396,1043), (1669436,147), (1669580,115), (1669584,1668160), (1669588,1111408), (1669692,35), (1669724,51)]
theorem chunkOK5 : chunk5.all wordOK = true := by kernel_rfl
def chunk6 : CatStartupTrace.Snapshot := [(1669772,35), (1669804,35), (1669836,67), (1670972,51), (1671020,4947), (1671084,0), (1671096,0), (1671108,0)]
theorem chunkOK6 : chunk6.all wordOK = true := by kernel_rfl
def chunk7 : CatStartupTrace.Snapshot := [(1671120,0), (1671132,0), (1671144,0), (1671156,0), (1671168,0), (1671180,0), (1671192,0), (1671204,0)]
theorem chunkOK7 : chunk7.all wordOK = true := by kernel_rfl
end CatParserResidualChecks0
