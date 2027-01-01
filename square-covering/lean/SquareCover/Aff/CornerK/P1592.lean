import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4223 : run (boxR T) 60 458752 720896 65536 65536 319488 327680 0x30e0c390c3830e70c8324320c9e0c3830e430e0c39c320c90c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4224 : run (boxR T) 60 327680 917504 65536 131072 319488 327680 0x320c90827041e0c8324209c10790824209c10782090827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4225 : run (boxR T) 60 458752 851968 65536 65536 319488 327680 0x301e0c079041c38130e70c3830e430e0c9e0c078070e4130e04c39c320c90c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
