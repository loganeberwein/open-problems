import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p130 : run (boxS T true false) 60 1179648 524288 1179648 524288 32768 40960 0x10c38270430e09e30430e09c0c38278e030e1c10c380e78c10c3830e70380e430e01c079e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p131 : run (boxS T true false) 60 2949120 524288 589824 524288 32768 40960 0x20932084c90c09380380e708430e0c39e70c3830e42093084e084c39e30c832430e0c39c10c383278e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p132 : run (boxS T true false) 60 3833856 262144 294912 262144 32768 40960 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
