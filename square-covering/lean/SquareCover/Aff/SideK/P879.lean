import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2551 : run (boxR T) 60 1572864 1572864 524288 524288 204800 212992 0xb02e0c0e3b08c3830e0b0c3830241eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2552 : run (boxR T) 60 262144 262144 262144 262144 212992 221184 0xe04c107b0421c10878009e04c903870c38430e1ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2553 : run (boxR T) 60 262144 786432 262144 262144 212992 221184 0x30e0c3900e70c383240e0c139e0b0430241e0841c39c0c8780907041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2554 : run (boxR T) 60 786432 524288 262144 524288 212992 221184 0x20b024c20c39382e0c381082704ec204c13bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
