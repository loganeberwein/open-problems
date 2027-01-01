import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4133 : run (boxR T) 60 1900544 65536 65536 65536 315392 319488 0x107041e04c10790c107830e7082409c0e0390782039070c3830e4209e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4134 : run (boxR T) 60 1900544 196608 65536 65536 311296 315392 0x701e01c390c3830e409c320c903830e7830e0c3903830e70430e0c39e70c07830e410c3830e7041e04320c9c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
