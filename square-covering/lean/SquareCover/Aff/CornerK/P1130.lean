import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3026 : run (boxR T) 60 327680 851968 65536 65536 204800 212992 0x301e01c0879038300e4e70209c38324093013841e0c84c139e021c382409304e04c39c10c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3027 : run (boxR T) 60 327680 983040 65536 65536 204800 212992 0x20390830e70c3832430e0c9e0c382430e09c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
