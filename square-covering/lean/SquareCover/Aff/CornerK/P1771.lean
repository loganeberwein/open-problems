import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4689 : run (boxR T) 60 1900544 1441792 65536 131072 352256 360448 0x30e04c10790c383270c380701e4304e0c39e084c138130e430e0c9c32090c82790c38241c3209087821308241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4690 : run (boxR T) 60 2031616 1441792 65536 131072 352256 360448 0x30e01c07904c138304e70c3807041e410704e04c39e041c38304e40e039c13084e041c1390c3827908241c0e090781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
