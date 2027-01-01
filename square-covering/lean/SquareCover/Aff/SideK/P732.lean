import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2116 : run (boxR T) 60 131072 786432 131072 262144 81920 90112 0x1070421e082430e01c079c038240e039e0c10380e7901c0e00790c138304e78070078041e404e010279e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2117 : run (boxR T) 60 393216 655360 131072 131072 81920 90112 0x2090827082409e0209c20908279080e409c1380e039082703241e7082430e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2118 : run (boxR T) 60 393216 917504 131072 131072 81920 90112 0x41e01082790209082780824209e70107241e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
