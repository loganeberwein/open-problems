import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1321 : run (boxS T true true) 60 2949120 5898240 589824 1179648 24576 32768 0x210870e084c3b0c3830ee0c38107041ec30e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1322 : run (boxS T true true) 60 4128768 5308416 589824 589824 24576 32768 0x107001e40e01079e041c0e01079038041e7b0807243204c9c2041c107908107041e7810701c3810704e4107041e041c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1323 : run (boxS T true true) 60 4128768 6488064 589824 589824 24576 32768 0x30e01c3b0832420c9c2090827820c9083270830e4201c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
