import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p506 : run (boxS T true false) 60 6782976 2621440 294912 524288 57344 65536 0x107041e041c10790c138304e7041c1078107041e4107041e041c1079e0c3830e430e0c39c304e0c1390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p507 : run (boxS T true false) 60 7667712 2621440 589824 524288 57344 65536 0xe0c3908270c3830e430e0c39e041c20907b0c3830e430e0c39c304e0c1390c3830e7830e0c3908270c3830e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
