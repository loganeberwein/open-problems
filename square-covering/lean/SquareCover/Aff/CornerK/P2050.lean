import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5413 : run (boxR T) 60 196608 393216 65536 131072 434176 442368 0x20390380e70c3830e41e0380e420c9c320c9079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5414 : run (boxR T) 60 327680 131072 65536 131072 434176 442368 0x108704209e041c10790824209c209082782090c380701e7082430e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
