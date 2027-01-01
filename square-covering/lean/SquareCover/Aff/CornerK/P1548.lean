import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4111 : run (boxR T) 60 589824 720896 65536 65536 311296 315392 0x209082704209e0824209c09082790824209c13820930e708241c38070e4107041e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4112 : run (boxR T) 60 589824 720896 65536 65536 315392 319488 0x82704209e0209c1082790824209c320c907820908270c84e70824c3820930e410701e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
