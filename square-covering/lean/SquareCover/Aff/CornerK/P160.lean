import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p428 : run (boxS T true false) 60 5013504 524288 294912 524288 24576 32768 0x1c078700701e1e030e4c0c393830e130c384e4c0c393030e4e0c384c30e1393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p429 : run (boxS T true false) 60 5603328 524288 294912 524288 24576 32768 0x101c078700701e1e030e4c0c393830e130c384e4c0c393030e4e0c384c30e1393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
