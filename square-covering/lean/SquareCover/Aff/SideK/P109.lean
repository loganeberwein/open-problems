import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p331 : run (boxS T true false) 60 6782976 524288 294912 524288 40960 49152 0x30e0c390c387030e1e0c8324c39030e0c3930c3830e4e7030e1c0c387830e40c3830e4c30e0c3939e3 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p332 : run (boxS T true false) 60 7372800 262144 294912 262144 40960 49152 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p333 : run (boxS T true false) 60 7225344 786432 147456 262144 40960 49152 0xe7801e70824030e70824e0209c20939e001e039c2090209c138082704e7900c3930324e0824c320c93930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p334 : run (boxS T true false) 60 7520256 786432 147456 262144 40960 49152 0xe10130c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
