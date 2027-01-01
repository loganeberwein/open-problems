import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p403 : run (boxS T true false) 60 7962624 786432 294912 262144 8192 16384 0x30e041c10790c0781070421e70c078107042039e4102702409e080e420c39c20c390c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p404 : run (boxS T true false) 60 8404992 262144 147456 262144 8192 16384 0x320c390c830e70830e420c39e0c3830e430e0c39c30e0c390c3830e790c3830e4c30e0c393830e0c3930c078301e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
