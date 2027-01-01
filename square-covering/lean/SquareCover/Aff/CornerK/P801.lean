import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2140 : run (boxR T) 60 983040 2031616 65536 65536 81920 90112 0x1c09078041e4108720c210279e02101078279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2141 : run (boxR T) 60 1179648 1179648 131072 131072 81920 90112 0x320c0790c8270c1383041e40701e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2142 : run (boxR T) 60 1179648 1441792 131072 131072 81920 90112 0x1030e700c9e01c0790c380c393030e41e7009c082430e09e10203938038421e7801e4308241e030e4c0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
