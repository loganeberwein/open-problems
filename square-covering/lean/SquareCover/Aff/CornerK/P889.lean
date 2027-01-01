import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2378 : run (boxR T) 60 1900544 131072 65536 131072 114688 122880 0x20c93041e0c381070e41c20c93908327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2379 : run (boxR T) 60 2031616 65536 65536 65536 114688 122880 0x20908270e08421c090279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2380 : run (boxR T) 60 2031616 196608 65536 65536 114688 122880 0x930e0c830e4c093908270c3830e4e0c3830e4c320c393830e0c3930c3830e4e421c0930e0c3830e4c20c93903279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
