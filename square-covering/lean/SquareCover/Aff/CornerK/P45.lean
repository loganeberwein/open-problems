import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p128 : run (boxS T true false) 60 3833856 786432 294912 262144 24576 32768 0x1c0209c10780827041e78004e039e70210c8327803209e430e0c390c83270824e0c380e430e0c39c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p129 : run (boxS T true false) 60 4423680 524288 294912 524288 24576 32768 0x1c078700701e1e030e4c0c393830e130c384e4c0c393030e4e0c384c30e09393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
