import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2212 : run (boxR T) 60 1441792 1310720 131072 262144 90112 98304 0x20130e40c9c0c3939080c9032727080c393024e40e09e080c9027240e0241c9c0e10c380e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2213 : run (boxR T) 60 1114112 1638400 65536 65536 90112 94208 0xc387021c0e090c801e780421e421038704c804e43209e00e0901078279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
