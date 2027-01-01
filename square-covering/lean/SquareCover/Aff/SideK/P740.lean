import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2137 : run (boxR T) 60 1507328 983040 65536 65536 81920 90112 0x409e101c09027830e7010724041c9e0421c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2138 : run (boxR T) 60 1703936 262144 131072 262144 81920 90112 0x701e009c0279301c0780701e40e0c39e0c3830e41c0701e0c07907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2139 : run (boxR T) 60 1966080 262144 131072 262144 81920 90112 0x30e0c3930c3830e41e0c8409c1027930c3841c1078027009e4e0c3830e4c30e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
