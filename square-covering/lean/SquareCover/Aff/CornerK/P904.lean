import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2423 : run (boxR T) 60 1376256 1966080 65536 131072 114688 122880 0x30e0c384c39070c3830e41e01c384204c39c30e10830e7901381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2424 : run (boxR T) 60 1507328 1966080 65536 131072 114688 122880 0x30e0c384c30e139070c3830e130c384e41e01c07824204c139c0701e1081304e790c830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2425 : run (boxR T) 60 1638400 1179648 65536 131072 114688 122880 0x209009c078070e4c30e0c3901304e7830e0c904c138130e70c8430e01c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
