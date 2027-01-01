import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3120 : run (boxR T) 60 1507328 131072 65536 131072 221184 229376 0x30e01c0790430e01c079c1080701e7830e0c3904c13830e70830e41304e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3121 : run (boxR T) 60 1441792 393216 131072 131072 221184 229376 0x20908270824209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3122 : run (boxR T) 60 1310720 786432 262144 262144 221184 229376 0x107041e084209c1087b041c107810704209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3123 : run (boxR T) 60 1638400 131072 65536 131072 221184 229376 0x30e0209c02790830e430e0c39c0c90c380701e7830e0c390c38270c3830e4304e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
