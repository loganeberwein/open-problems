import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1784 : run (boxS T true true) 60 8847360 5898240 589824 1179648 16384 24576 0x107041e041c107b041c1078107041ee041c107810c380701e70430e01c9ec107041e0430e1c10c87bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1785 : run (boxS T true true) 60 7667712 7667712 589824 589824 16384 24576 0x20c13902704c2138209070e42041c9e02409c2041c90810727b030e41c0c39078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1786 : run (boxS T true true) 60 7372800 8847360 294912 589824 16384 24576 0x107041e043204c139c10830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
