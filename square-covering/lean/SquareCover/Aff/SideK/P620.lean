import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1784 : run (boxS T true true) 60 7815168 9289728 147456 147456 24576 32768 0x79e002409e0409c209080727900902780902708132421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1785 : run (boxS T true true) 60 8110080 9142272 147456 294912 24576 32768 0x209080727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1786 : run (boxS T true true) 60 8552448 7667712 294912 589824 24576 32768 0x100701e7041e0c1078107041e4107041e041c1079c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1787 : run (boxS T true true) 60 9142272 7667712 294912 589824 24576 32768 0x100701e70401c079e0c38107041e4107041e041c1079c30e041c1079041c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
