import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3987 : run (boxR T) 60 851968 655360 65536 131072 303104 311296 0x10708240e039e041c20903827908240e039c30e0c390c3830e782090380e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3988 : run (boxR T) 60 983040 655360 65536 131072 303104 311296 0x301e0c07901c107807041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3989 : run (boxR T) 60 917504 917504 131072 131072 303104 311296 0x3041e01c10790c3830e7041c07810701e410708241e0c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
