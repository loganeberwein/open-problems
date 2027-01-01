import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4330 : run (boxR T) 60 327680 655360 65536 131072 327680 335872 0x2090827041e0824209c107908241c107820907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4331 : run (boxR T) 60 458752 589824 65536 65536 327680 335872 0x30e0c390c3830e70c8324209e0c3830e430e0c39c320c908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4332 : run (boxR T) 60 458752 720896 65536 65536 327680 335872 0x130e04c390c3830e70c3830e4320c9e0c3830e430e0c39c320c90c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
