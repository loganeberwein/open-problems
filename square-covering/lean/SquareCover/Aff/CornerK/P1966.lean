import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5194 : run (boxR T) 60 458752 393216 65536 131072 409600 417792 0x102702420c079e0383009e430e09c30e01c3904c107832790824209c30e090782108270421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5195 : run (boxR T) 60 65536 655360 65536 131072 409600 417792 0x301e0c39084c3830e70c84e01c38324320c9c3903830e4209c30e0c3903830e7830e0c39080e70c832430e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
