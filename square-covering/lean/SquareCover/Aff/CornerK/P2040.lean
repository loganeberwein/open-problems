import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5385 : run (boxR T) 60 458752 1179648 65536 131072 425984 434176 0x2090c3830e70824209e0824320c9c10827903824c30e0c39038278209070c8324209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5386 : run (boxR T) 60 393216 1441792 131072 131072 425984 434176 0x10701e01c39084209c107810827041e70c10783041e407041e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5387 : run (boxR T) 60 65536 1638400 65536 65536 425984 434176 0x30e0c390c3830e7041c21087830e410708421e041c39e03840e09c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
