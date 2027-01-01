import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4003 : run (boxR T) 60 1769472 393216 65536 131072 303104 311296 0x210870c380e430e039e041c210790824209c30e090c3827810870421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4004 : run (boxR T) 60 1867776 65536 32768 65536 303104 307200 0x320c90c3830e70430e0c39e0430e0c39c10c83279041c209078090703830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4005 : run (boxR T) 60 1933312 65536 32768 65536 303104 307200 0x30e0c39070c3830e4039e0c3830e41c30e0c3903830e7904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
