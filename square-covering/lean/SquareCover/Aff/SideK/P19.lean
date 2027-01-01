import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p65 : run (boxS T true false) 60 4423680 786432 294912 262144 24576 32768 0x701e1c01c0787830e7001c078700701e1e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p66 : run (boxS T true false) 60 1179648 524288 1179648 524288 32768 40960 0xc3830e7030e0c39e3030e0c39c0c3830e78e030e0c39c0c3830e78c0c3830e7030e0c39e3a (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
