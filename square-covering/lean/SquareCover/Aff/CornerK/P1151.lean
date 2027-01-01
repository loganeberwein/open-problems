import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3078 : run (boxR T) 60 1703936 262144 131072 262144 212992 221184 0x901c0780701e702430e01c079e041c1087813084e4107041e0c39c090827024209e0841c21079041c20908781304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3079 : run (boxR T) 60 1966080 262144 131072 262144 212992 221184 0x320c3901c0781304e703240701e041c079e0209c078107041e4213084e0c39c107041e04c1390841c107830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
