import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4731 : run (boxR T) 60 1900544 655360 65536 131072 360448 368640 0x107041e041c0790410701e04c079c101c878101c80727041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4732 : run (boxR T) 60 2031616 655360 65536 131072 360448 368640 0x101c0780727041e041c10790c138304e4209c10701e01c90c138304e781301e04c07903830e701c84304e04c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4733 : run (boxR T) 60 1966080 917504 131072 131072 360448 368640 0x30e0c3901c078070e70c3830e4070e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
