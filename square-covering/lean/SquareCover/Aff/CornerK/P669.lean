import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1782 : run (boxS T true true) 60 7667712 5308416 589824 589824 16384 24576 0x20107908041e7041c8410721e08041e4301e01079c1072107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1783 : run (boxS T true true) 60 7667712 6488064 589824 589824 16384 24576 0x20908270810724321e08041e4201079c10721041c87b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
