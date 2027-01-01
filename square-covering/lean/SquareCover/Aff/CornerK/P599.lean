import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1610 : run (boxS T true true) 60 8552448 589824 294912 589824 32768 40960 0x30e01c079081304e70c380701e40e04c139e0c3830e420c39c30e0c390c38304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1611 : run (boxS T true true) 60 9142272 589824 294912 589824 32768 40960 0x30e0c39030e70c38301e40c139e0c3830e4039c30e0c39030e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1612 : run (boxS T true true) 60 8847360 1769472 589824 589824 32768 40960 0x107041e041c107b08421c107821087041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1613 : run (boxS T true true) 60 7667712 2949120 589824 589824 32768 40960 0x1070824209e041c209027b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
