import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1816 : run (boxS T true true) 60 6488064 8257536 589824 1179648 40960 49152 0x107041e0c3830e41c30e0c3907b041c107830e0c39070c3830e41ee0c382c30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1817 : run (boxS T true true) 60 7667712 5898240 589824 1179648 40960 49152 0x30e03b041c107810704ee01c0781070241ec090827208324209c13bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1818 : run (boxS T true true) 60 8552448 5308416 294912 589824 40960 49152 0x3209041c8327041e041c8107241072041c39c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
