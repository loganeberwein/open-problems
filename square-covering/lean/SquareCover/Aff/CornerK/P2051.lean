import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5415 : run (boxR T) 60 458752 131072 65536 131072 434176 442368 0x320c390c3830e70c3830e41e0c3830e4320c9c20c907902409c20908278210830e708240e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5416 : run (boxR T) 60 393216 393216 131072 131072 434176 442368 0x701e0c07904209c2090c80e781082708240e09e704209c20908278108270824209e4209082708241e082420c9c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
