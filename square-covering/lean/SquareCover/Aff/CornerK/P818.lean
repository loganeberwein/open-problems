import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2182 : run (boxR T) 60 1769472 917504 65536 131072 90112 98304 0x30e104c1380701e70841304039e021c0879e00701e0c39c10c3830e79024c2039078204c13930c09381304e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2183 : run (boxR T) 60 1966080 655360 131072 131072 90112 98304 0x100701e01c079c01c07878072708240721e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
