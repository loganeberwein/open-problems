import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p48 : run (boxS T false false) 60 1310720 786432 262144 262144 8192 16384 0x1082704209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p49 : run (boxS T false false) 60 1835008 262144 262144 262144 8192 16384 0x8270209e01c0790c3830e4c30e0c393830e0930c3824e70209c082780701e430e0c3930c3830e4e0c3824c30e0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p50 : run (boxS T false false) 60 1835008 786432 262144 262144 8192 16384 0x1082704209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p51 : run (boxS T false false) 60 1310720 524288 262144 524288 16384 24576 0x1082704209e0409c1027808270209e4c10270409e0209c082793b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
