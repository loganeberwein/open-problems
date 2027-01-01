import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4135 : run (boxR T) 60 1867776 196608 32768 65536 315392 319488 0x107041e041c10790c3832430e0c39c10c3830e783210c3830e70430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4136 : run (boxR T) 60 1933312 196608 32768 65536 315392 319488 0x10c3830e704321e04320c9c079038241c30e0c390827820c39070c3830e40e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4137 : run (boxR T) 60 2031616 65536 65536 65536 311296 319488 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c304e04c1390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
