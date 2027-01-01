import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4259 : run (boxR T) 60 2031616 65536 65536 65536 319488 327680 0x30e0c390c3830e70c38130e430e0c39e0c3830e430e0c39c3041e0c1390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4260 : run (boxR T) 60 2031616 196608 65536 65536 319488 323584 0x13041e041c10790c3830e708241c30e0c39082782039070c3830e40e09e4107041e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
