import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3568 : run (boxR T) 60 458752 1245184 65536 65536 274432 278528 0x132041c903801e70c1078304209e41070824e041c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3569 : run (boxR T) 60 327680 1376256 65536 65536 270336 274432 0x3024209e01c2090827904209c20938108270824e70824c3820930e43209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3570 : run (boxR T) 60 327680 1376256 65536 65536 274432 278528 0x30209e0c10827904209c20908278108270824e70824209c382090870e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
