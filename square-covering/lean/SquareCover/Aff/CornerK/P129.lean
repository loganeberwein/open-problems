import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p343 : run (boxS T true false) 60 8331264 65536 73728 65536 0 4096 0x320c390c3830e70c3830e413084e04c9e0c381070e4070209e0420c39c1083279c30e01c13904c8130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p344 : run (boxS T true false) 60 8331264 196608 73728 65536 0 4096 0x30e0c390c3830e7009e0c81070e432041c39c0c3903830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
