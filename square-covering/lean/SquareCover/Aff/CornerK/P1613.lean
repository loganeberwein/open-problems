import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4278 : run (boxR T) 60 393216 1179648 131072 131072 319488 327680 0x30e0c39041c10827810704209e701c0780702409e4209080e70824320c9e08240e039c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4279 : run (boxR T) 60 393216 1441792 131072 131072 319488 327680 0x107041e08241c209079041c1078107041e7041c10780907041e410704e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
