import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p314 : run (boxS T true false) 60 7962624 262144 294912 262144 24576 32768 0xc930324e0824c320c9393030e4c04c0c39393830e0c07930c30e0c079381030e70c078301e40824c39e4e4e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p315 : run (boxS T true false) 60 7962624 786432 294912 262144 24576 32768 0x90c078301e70380e4300e1e0209c100e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
