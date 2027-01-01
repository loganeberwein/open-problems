import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4229 : run (boxR T) 60 720896 327680 65536 65536 319488 327680 0x30e0c390c3830e70c3830e430e0c9e0c3830e430e0c9c320c908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4230 : run (boxR T) 60 720896 458752 65536 65536 319488 327680 0x10704209e041c2093904c38130e70c3830e430e0c39e041c209381070824e420930e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4231 : run (boxR T) 60 917504 131072 131072 131072 319488 327680 0x3041e041c209082790c3830e70824c138321300e4e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
