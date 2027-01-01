import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2082 : run (boxR T) 60 1114112 655360 65536 131072 81920 90112 0x9070e084c090790c8270c824e01c21027801e404e09c204209c901070e7902409c80e09082701324e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2083 : run (boxR T) 60 1245184 655360 65536 131072 81920 90112 0x39070830e4209e0c3830e41c30e0c390879041c21087810708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
