import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p139 : run (boxS T true false) 60 3686400 786432 147456 262144 40960 49152 0xc9c210780c827041e70c3830e4320c9e0082704e021c39c30e0c390c83279009320824c3930e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p140 : run (boxS T true false) 60 3981312 786432 147456 262144 40960 49152 0x70e1030e0c3930c0393830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p141 : run (boxS T true false) 60 4423680 524288 294912 524288 40960 49152 0x701e1030e0930c3824e701c07840c3830e4c30e0c3939e3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
