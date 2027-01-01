import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4206 : run (boxR T) 60 1769472 1900544 65536 65536 311296 319488 0x90c8270421e0421c1390c383241c1382090870e70c824130e0c9e041c3830e4130e09c20c9083279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4207 : run (boxR T) 60 1769472 2031616 65536 65536 311296 319488 0x20c39007830e70c3832430e0c9e0c1380e430e0c39c32041c390c830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4208 : run (boxR T) 60 1900544 1638400 65536 65536 311296 319488 0x907084209e0c83241c09079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
