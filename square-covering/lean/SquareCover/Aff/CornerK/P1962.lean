import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5184 : run (boxR T) 60 1441792 1835008 131072 262144 401408 409600 0x827040e1e0380e40e0c39c107041e01c0790c381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5185 : run (boxR T) 60 1835008 1310720 262144 262144 401408 409600 0x7041e08240c3832701e0c079c30e0390c38070e7b0430e039c320c390c830e7830e0c390c3830e70824320c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5186 : run (boxR T) 60 1835008 1835008 262144 262144 401408 409600 0x107041e04c3b04c10780701ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
