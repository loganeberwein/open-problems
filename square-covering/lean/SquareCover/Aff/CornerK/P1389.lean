import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3714 : run (boxR T) 60 1114112 1638400 65536 65536 278528 286720 0x20c9027041e0138240e1c320c3908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3715 : run (boxR T) 60 1114112 1769472 65536 65536 278528 286720 0x1070e0824209c07908130e70832420c9e0421c10827810701e43080e41e02139c0720c39024c38209302409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3716 : run (boxR T) 60 1245184 1703936 65536 131072 278528 286720 0xe090870824c20c907821303824e430e039e0841c1304e0c0790879041c20908783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
