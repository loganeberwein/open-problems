import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2170 : run (boxR T) 60 1638400 196608 65536 65536 94208 98304 0x210c3830e4c320c90c3830e7830e0c3930c8324304e0c39e70240832701e030e04c39c083279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2171 : run (boxR T) 60 1769472 65536 65536 65536 90112 98304 0x107041e04c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2172 : run (boxR T) 60 1769472 196608 65536 65536 90112 94208 0x10c3824c30e0c3938209303824e70430e0c3930c3830e4e0c380e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
