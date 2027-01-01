import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4170 : run (boxR T) 60 327680 1769472 65536 65536 311296 319488 0x30e0c390c3830e70c3830e430e0c39e04c13810704e430e0c39c30e04c1390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4171 : run (boxR T) 60 458752 1638400 65536 65536 311296 319488 0x30e0c3908270c830e4209e0c38130e420c39c30e0c3908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4172 : run (boxR T) 60 458752 1769472 65536 65536 311296 315392 0x870824209e0c210827908241c209382090827082409e70824c1382090827041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
