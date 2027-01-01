import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2184 : run (boxR T) 60 1900544 917504 65536 131072 90112 98304 0x70e0c390821304e70c383241304e04c39e0301e01c079c01c07830e790c13813004e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2185 : run (boxR T) 60 2031616 917504 65536 131072 90112 98304 0x10700c9e021c07907021c078070e40139e0c384093084e04c139c30e104c1380701e790c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
