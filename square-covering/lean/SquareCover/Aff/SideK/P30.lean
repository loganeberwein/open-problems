import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p99 : run (boxS T true false) 60 589824 2621440 589824 524288 16384 24576 0x30e04c10790c83270c8324e0cb0c8e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p100 : run (boxS T true false) 60 1769472 2621440 589824 524288 16384 24576 0xc39030e70830e40c39e030e40c39c0c39030e7b0c3830e420c39c30e0c390c3830e780c39032708324ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
