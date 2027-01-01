import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2334 : run (boxR T) 60 2031616 655360 65536 131072 114688 122880 0x8270321e104c0e13821304e7041304e04c139e0842093084e0c39c10c38301e790c83030e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2335 : run (boxR T) 60 1966080 917504 131072 131072 114688 122880 0x1072084c0c9079041c83041e703241e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
