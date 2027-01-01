import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5435 : run (boxR T) 60 1114112 393216 65536 131072 434176 442368 0x209080e704209e0832430e0c39c08327908241c20908278209070c830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5436 : run (boxR T) 60 1245184 393216 65536 131072 434176 442368 0x209070380e4209e0824209c30e0c13908279041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
