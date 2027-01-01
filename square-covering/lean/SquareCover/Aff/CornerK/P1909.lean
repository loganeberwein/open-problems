import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5047 : run (boxR T) 60 1835008 1835008 262144 262144 385024 393216 0x907041e0c107b041c0782090708240e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5048 : run (boxR T) 60 131072 262144 131072 262144 393216 401408 0x30e0c21390c380e70824c2090827821087084209e430e0c0939e0c3830e4209c30e090827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5049 : run (boxR T) 60 393216 262144 131072 262144 393216 401408 0x10704e04c1390c383270c3830e430e09e0c383241087021e0c0879c30e039041c13810701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
