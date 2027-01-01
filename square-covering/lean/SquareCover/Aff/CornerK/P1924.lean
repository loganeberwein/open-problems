import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5087 : run (boxR T) 60 1900544 589824 65536 65536 393216 401408 0x30e090870c382421e08241c2090279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5088 : run (boxR T) 60 1900544 720896 65536 65536 393216 397312 0x107041e04c10790c3827041c21078210704209e4304e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5089 : run (boxR T) 60 1900544 720896 65536 65536 397312 401408 0x30e01c107901c0781304e704c10781070241e40701e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5090 : run (boxR T) 60 2031616 589824 65536 65536 393216 401408 0x30e090870c382421e084c2139 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
