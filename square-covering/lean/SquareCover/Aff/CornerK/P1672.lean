import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4425 : run (boxR T) 60 327680 655360 65536 131072 335872 344064 0x2090827041e0824209c107908241c107820907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4426 : run (boxR T) 60 458752 589824 65536 65536 335872 344064 0x30e0c390c830e70824209e0c3830e430e0c39c20c908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4427 : run (boxR T) 60 458752 720896 65536 65536 335872 344064 0x704e041c1390c3830e70c3830e4320c9e041c38130e430e0c39c30e0c390c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
