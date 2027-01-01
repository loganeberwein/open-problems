import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2431 : run (boxR T) 60 2031616 1114112 65536 65536 114688 122880 0x70e0421c9041c3821087270c84321e0c1078301304e4e430409e09c004e4e0138130e409c130e0c07939009027279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2432 : run (boxR T) 60 1998848 1245184 32768 65536 114688 118784 0x4c901301e021c079c01c3830e7810c3830e7030e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
