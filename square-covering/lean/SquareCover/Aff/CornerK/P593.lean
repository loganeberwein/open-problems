import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1592 : run (boxS T true true) 60 7667712 2949120 589824 589824 24576 32768 0x209082708421e0241c2107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1593 : run (boxS T true true) 60 7372800 4128768 294912 589824 24576 32768 0x104c1381304e704130e04c39e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1594 : run (boxS T true true) 60 7962624 4128768 294912 589824 24576 32768 0x32007904c381308241e701c38107242090704e083241c139e0804e4209c1072041c904c81327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1595 : run (boxS T true true) 60 8847360 2949120 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
