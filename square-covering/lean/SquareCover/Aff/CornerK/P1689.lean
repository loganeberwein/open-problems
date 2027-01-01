import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4471 : run (boxR T) 60 458752 1703936 65536 131072 335872 344064 0x30e0c390c38270c3830e43209e0c38324209c30e090827908241c20907820907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4472 : run (boxR T) 60 327680 1966080 65536 131072 335872 344064 0x20908270824209e0830e4320c39c20908327908324320c39c2090830e7830e0c390c3830e70c3830e430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
