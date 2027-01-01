import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2918 : run (boxR T) 60 1966080 786432 131072 262144 180224 188416 0x3201c079041c10278213084e70807009e41030e70420c39e0841c21079e0c3824209c304e0c390827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2919 : run (boxR T) 60 262144 1310720 262144 262144 180224 188416 0x20908270e021c82430e0c3930c824e0c8324c10279c1040e09c0878108701e7b0c20908278101c3830e70824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
