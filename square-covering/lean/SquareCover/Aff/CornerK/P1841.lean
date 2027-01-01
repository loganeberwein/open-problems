import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4867 : run (boxR T) 60 1245184 1769472 65536 65536 372736 376832 0xe0c3903830e70c107810708421e43041e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4868 : run (boxR T) 60 1114112 1900544 65536 65536 368640 376832 0x9027041e041c3902409c10781070e70c38324070e0c9e0c382430e09c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4869 : run (boxR T) 60 1114112 2031616 65536 65536 368640 376832 0x10701e0c390409c1078070e70c382430e0c9e0c8243209c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
