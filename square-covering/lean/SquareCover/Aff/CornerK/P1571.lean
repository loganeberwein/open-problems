import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4168 : run (boxR T) 60 196608 2031616 65536 65536 311296 319488 0x10704e041c107904c381070e70c3830e430e0c39e041c10780c907041e410704e041c1079c130e041c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4169 : run (boxR T) 60 327680 1638400 65536 65536 311296 319488 0x20c908270824209e0c3830e4209c320c3908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
