import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2223 : run (boxR T) 60 1441792 1310720 131072 262144 90112 98304 0x9324c09390327080c3930324e409e00724040c9c9c1027b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2224 : run (boxR T) 60 1114112 1638400 65536 65536 90112 94208 0x301c209082780421e42103870c80e43209e0209038279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2225 : run (boxR T) 60 1114112 1638400 65536 65536 94208 98304 0x304209e1013801e7080e43209c382108270240c9e409072038242039c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
