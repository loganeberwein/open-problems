import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5163 : run (boxR T) 60 1900544 851968 65536 65536 401408 409600 0x30e0c1390827041c07810701e404e04c1079e0c10781301e40e0139c0721041c107810701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5164 : run (boxR T) 60 1900544 983040 65536 65536 401408 409600 0x10c078327041e040721c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5165 : run (boxR T) 60 2031616 917504 65536 131072 401408 409600 0x30e0c390270c3832430e0c39e0c3830e40e0c39c07210c381301e79041c20907820902703830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
