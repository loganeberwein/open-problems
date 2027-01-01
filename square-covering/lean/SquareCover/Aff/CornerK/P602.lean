import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1620 : run (boxS T true true) 60 9289728 4423680 147456 294912 32768 40960 0x210130e70840c39e0430e0c39c10c3830e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1621 : run (boxS T true true) 60 5308416 1179648 589824 1179648 40960 49152 0x107041e041c107b041c1078107041ee041c107810830e70420c39ec107041e040e0c39c10c3830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
