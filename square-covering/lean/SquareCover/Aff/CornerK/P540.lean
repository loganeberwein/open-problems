import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1438 : run (boxS T true true) 60 8404992 3096576 147456 147456 0 8192 0x107041e0041c107901304e70107041e404c139e40241c09079c20090272402409c9c90802409c900902727279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1439 : run (boxS T true true) 60 8331264 3391488 73728 147456 0 4096 0x20090272402409c9c90802409c90090272727 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
