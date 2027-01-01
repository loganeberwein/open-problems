import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4981 : run (boxR T) 60 720896 917504 65536 131072 385024 393216 0x30e0c3900e70c832430e0c39e0c3807241301e04c1079c20901c078070e790c832430e09c0390878210704c13830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4982 : run (boxR T) 60 917504 655360 131072 131072 385024 393216 0x301e041c09027901c107810270841e708241c3209087810704e40930e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
