import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1639 : run (boxS T true true) 60 6488064 3538944 589824 1179648 49152 57344 0x2107041e041c107b040e0c39c10c3830e7810704ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1640 : run (boxS T true true) 60 7667712 1179648 589824 1179648 49152 57344 0x107041e041c10827b041c1078107041ee041c09078209070c8241ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
