import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1157 : run (boxS T true true) 60 3833856 4128768 294912 589824 16384 24576 0x41e01079010827804209e7041c8410721e01078041e404e01079c1072104c87b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1158 : run (boxS T true true) 60 4423680 4128768 294912 589824 16384 24576 0xc390830e70107830409e40409e0c108279e041c04e010790804e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
