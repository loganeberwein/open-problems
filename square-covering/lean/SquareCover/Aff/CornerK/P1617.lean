import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4286 : run (boxR T) 60 458752 1703936 65536 131072 319488 327680 0x30e04c390830e70c3830e4209e041c380907024e430e0c39c30e0c390c3830e790824209c2090827820908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4287 : run (boxR T) 60 327680 1900544 65536 65536 319488 327680 0x30e04c1390c3830e70c3830e430e0c39e041c138107041e430e04c39c1304e041c10790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
