import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p430 : run (boxS T true false) 60 6193152 524288 294912 524288 24576 32768 0x101c0787040701e1e030e4c0c393830e130c384e4c0c393030e4e0c384c30e1393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p431 : run (boxS T true false) 60 6782976 524288 294912 524288 24576 32768 0x101c0787040701e1e030e4c0c393830e130c384e4c0c393030e4e0c384c30e1393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p432 : run (boxS T true false) 60 7372800 262144 294912 262144 24576 32768 0x324c393030e4e0c824c382130e4c30e0c9393030e4c0c393830e130c384e4e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
