import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5212 : run (boxR T) 60 1376256 458752 65536 65536 409600 417792 0x304e04c1390830e704c078072430e0c39e04c07810701e430e0c39c072090c13830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5213 : run (boxR T) 60 1507328 393216 65536 131072 409600 417792 0x2090830e7080e420c39e0c3830e430e0c39c04e04c1390c3830e790c3830e430e09c30e0c390c827821070841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
