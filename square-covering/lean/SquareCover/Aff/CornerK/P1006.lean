import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2689 : run (boxR T) 60 655360 786432 131072 262144 147456 155648 0x1070c107813041e4320c9e0380e41304e04c39c320c90c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2690 : run (boxR T) 60 917504 786432 131072 262144 147456 155648 0x107041e030e0c39c0c3832780c387241304e04c139c0c872104c13813024e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2691 : run (boxR T) 60 1179648 262144 131072 262144 147456 155648 0x3209087041e0843209c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2692 : run (boxR T) 60 1441792 131072 131072 131072 147456 155648 0x1070241e02409c13904c1078090270e70c3832430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
