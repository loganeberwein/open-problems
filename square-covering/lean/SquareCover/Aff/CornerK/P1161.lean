import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3105 : run (boxR T) 60 393216 655360 131072 131072 221184 229376 0x209070e08241c13904c381070e70c13813041e430e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3106 : run (boxR T) 60 393216 917504 131072 131072 221184 229376 0x1304209e041c108790209c20908278070824209e70824209c2107820908270409e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3107 : run (boxR T) 60 589824 131072 65536 131072 221184 229376 0x30e0c390420c39c10830e7810c3870430e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
