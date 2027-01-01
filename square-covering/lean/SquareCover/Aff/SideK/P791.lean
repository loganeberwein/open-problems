import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2288 : run (boxR T) 60 1703936 786432 131072 262144 106496 114688 0x30e41c0c3939032700c9383209304e41e0430e0c9070c841e009c0279c101c078027009e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2289 : run (boxR T) 60 1900544 655360 65536 131072 106496 114688 0x102720c0902790c381070e409c30e0c3907830e0c9070c82409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2290 : run (boxR T) 60 2031616 655360 65536 131072 106496 114688 0x1c078701e090c3830e4c30e0c393830e04c3930c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
