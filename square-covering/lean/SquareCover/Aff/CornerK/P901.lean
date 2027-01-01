import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2411 : run (boxR T) 60 917504 1703936 131072 131072 114688 122880 0x107013801e430e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2412 : run (boxR T) 60 851968 1966080 65536 131072 114688 122880 0x30e0c384c30e139070c3830e130c384e41e01c07824204c139c0701e09081304e7900781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2413 : run (boxR T) 60 983040 1966080 65536 131072 114688 122880 0x30e0384c30e139070c3830e130c384e41e01c078420c139c0701e09081304e79081304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2414 : run (boxR T) 60 1179648 1310720 131072 262144 114688 122880 0x20907041e040701e1c07b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
