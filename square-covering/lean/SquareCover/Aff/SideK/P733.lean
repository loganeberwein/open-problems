import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2119 : run (boxR T) 60 655360 262144 131072 262144 81920 90112 0x13204c1390c38270384209e04c1381304e40c3830e72030e0c39c9c1304e04c139038301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2120 : run (boxR T) 60 917504 262144 131072 262144 81920 90112 0x10c3830e7038430e0c39e00e40270209e0209c08279c0e0c1390209c03830e7803830e7030e0c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
