import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1078 : run (boxS T true false) 60 5603328 3670016 294912 524288 40960 49152 0x701e4107041e041c1079c01c079041c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1079 : run (boxS T true false) 60 6488064 3670016 589824 524288 40960 49152 0x30e430e0c39c0c390c3830e7b00c390c3830e70301e43041e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
