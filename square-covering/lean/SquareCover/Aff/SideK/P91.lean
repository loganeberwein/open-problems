import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p283 : run (boxS T true false) 60 7520256 393216 147456 131072 20480 24576 0x701e1030e0c3930c3830e4e701c07840c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p284 : run (boxS T true false) 60 7372800 786432 294912 262144 16384 24576 0x301e041c10790824082704e0209c139c30e0c39382090209c138082704e70c38324e700e039c1381082704e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p285 : run (boxS T true false) 60 7815168 131072 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
