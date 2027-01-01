import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4173 : run (boxR T) 60 458752 1769472 65536 65536 315392 319488 0x2090270824e04209c2090827904c381070e70c380930e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4174 : run (boxR T) 60 327680 1900544 65536 65536 311296 315392 0x30e0c390c830e703241e0380e430e0c39c320c39079041c1078320c907041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
