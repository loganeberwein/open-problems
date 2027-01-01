import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2283 : run (boxR T) 60 1114112 2031616 65536 65536 98304 106496 0x41e10210827801e70824209c81087024e409320824209c9e007084209e010790421c0902783084209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2284 : run (boxR T) 60 1245184 1966080 65536 131072 98304 106496 0x21087 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2285 : run (boxR T) 60 1441792 1835008 131072 262144 98304 106496 0xe09021c0780e708240720c9e0c384c30e0907804c1387041304e09e4204c139c21070841e0430e1c3901304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
