import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2363 : run (boxR T) 60 1769472 1966080 65536 131072 114688 122880 0x30e4c0c3939300c393030e4e4e040c39c1030e7824030e4c0c3939c1030e70404c139e0c3900c393030e4e79030e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2364 : run (boxR T) 60 1966080 1703936 131072 131072 114688 122880 0x20c9083270e038430e1c0c9032790c820c90832724320c9c3808701e104c1383270324041c9e70409e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
