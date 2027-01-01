import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4348 : run (boxR T) 60 720896 589824 65536 65536 327680 331776 0x30e0c390c0783041e7041c209082781070824209e41082708241e04209c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4349 : run (boxR T) 60 720896 589824 65536 65536 331776 335872 0x304e0c1390c078301e7041c209082781070824209e41070824209e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
