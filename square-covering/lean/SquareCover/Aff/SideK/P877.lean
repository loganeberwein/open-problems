import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2544 : run (boxR T) 60 786432 1835008 262144 262144 196608 204800 0x230c090278024ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2545 : run (boxR T) 60 1572864 1572864 524288 524288 196608 204800 0xb082e08c30e0bb082c3830e0c3b0c07810700e0c39eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2546 : run (boxR T) 60 262144 524288 262144 524288 204800 212992 0x301e10c381300e409e70409070e0c39e0c093b043209c0e09078130ee04c087830ec0701e0c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2547 : run (boxR T) 60 786432 524288 262144 524288 204800 212992 0x80e4e0b0c38304e4c130e009c02790830e782e01c1087832c30e0bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
