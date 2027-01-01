import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1395 : run (boxS T true true) 60 6193152 589824 294912 589824 32768 40960 0xc3830e7030e0c39e0413041e0409c10279c1041c0780830e7020c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1396 : run (boxS T true true) 60 6782976 589824 294912 589824 32768 40960 0xc3830e7030e0c39e041304e04c139c104c138130409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1397 : run (boxS T true true) 60 6488064 1769472 589824 589824 32768 40960 0x30e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1398 : run (boxS T true true) 60 5308416 3538944 589824 1179648 32768 40960 0xc390830e7030e420c079e04c13b030e4201c079c0c39080701e78107041ee082c3041e03bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
