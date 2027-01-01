import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1076 : run (boxS T true false) 60 8847360 3670016 589824 524288 32768 40960 0xc381304e430e0c39c30e04c1390c3830e7b030e041c32090790c38107041e70c38130e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1077 : run (boxS T true false) 60 5013504 3670016 294912 524288 40960 49152 0x701e4107041e041c1079c01c03879040e039c0e0390c3830e7810380e703830e430e0c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
