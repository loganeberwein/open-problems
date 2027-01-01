import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p60 : run (boxS T true false) 60 3981312 262144 147456 262144 24576 32768 0x4c1393004c3930324e4e04c38030e700c39e4c30e0209c3930c8324e0209c380870e40824c39c320c939393 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p61 : run (boxS T true false) 60 3686400 786432 147456 262144 24576 32768 0x38430e0c39e00c3830e790209c13808270e4209320824c9c320c93808270e0390824209c3820908270e70c8324e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
