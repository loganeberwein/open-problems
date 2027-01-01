import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2214 : run (boxR T) 60 1114112 1638400 65536 65536 94208 98304 0x84209e1013801e70804e43209c38209013827032404c9e4093203824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2215 : run (boxR T) 60 1114112 1769472 65536 65536 90112 98304 0x70421c2090278084209e40e09082720421c2090c8279e0041e10210827801e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2216 : run (boxR T) 60 1245184 1703936 65536 131072 90112 98304 0x20901c0780c38727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2217 : run (boxR T) 60 1179648 1966080 131072 131072 90112 98304 0x209082700078782401087801e4070824209e010879e1e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
