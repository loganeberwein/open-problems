import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2828 : run (boxR T) 60 851968 1179648 65536 131072 163840 172032 0x30e0c90824c138130e7030e0c39e024301e01c39c090c3832790830e41c20c390781300e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2829 : run (boxR T) 60 983040 1114112 65536 65536 163840 172032 0x20c390870830e421e0841c21079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2830 : run (boxR T) 60 983040 1245184 65536 65536 163840 167936 0x10c38327021e021c390c38038324e70c38324209304e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
