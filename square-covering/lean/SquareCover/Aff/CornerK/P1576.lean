import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4180 : run (boxR T) 60 458752 1900544 65536 65536 311296 315392 0xe0390c3830e701c10c380e7807040e1e40e039083270c3830e409e040e039c30e0c390c830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4181 : run (boxR T) 60 458752 1900544 65536 65536 315392 319488 0x30e0390c210827830209e7042039c30e0c390830e7810870380e430e0c39e42090827041e080e4209c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
