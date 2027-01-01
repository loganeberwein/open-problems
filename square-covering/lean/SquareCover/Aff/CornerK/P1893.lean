import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5005 : run (boxR T) 60 1900544 589824 65536 65536 385024 393216 0x2090703804e4209e082409c304e04c107908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5006 : run (boxR T) 60 1900544 720896 65536 65536 385024 389120 0x21070209e009c904c1078130241e70824209070209e01c0879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5007 : run (boxR T) 60 1900544 720896 65536 65536 389120 393216 0x1070241e041c07903804e7009c3808724130241e041c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
