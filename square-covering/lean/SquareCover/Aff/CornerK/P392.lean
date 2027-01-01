import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1073 : run (boxS T true false) 60 5603328 3670016 294912 524288 32768 40960 0xc078304e43041e0c39c0701e041c1079041c10783041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1074 : run (boxS T true false) 60 6488064 3670016 589824 524288 32768 40960 0xc3830e430e0c39c30e0c390c3830e7b030e0c390c3830e70c3830e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1075 : run (boxS T true false) 60 7667712 3670016 589824 524288 32768 40960 0xc3830e420c9c30e0c390827b030e0c3903830e70c3830e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
