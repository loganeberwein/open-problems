import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p757 : run (boxS T true true) 60 4423680 294912 294912 294912 32768 40960 0x4c139030e0c39c0c3830e780c3830e7030e0c39e701381304e40c3830e7030e0c39e030e0c39c0c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p758 : run (boxS T true true) 60 4423680 884736 294912 294912 32768 40960 0xc3830e7030e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p759 : run (boxS T true true) 60 4128768 1769472 589824 589824 32768 40960 0x3041e0c13b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
