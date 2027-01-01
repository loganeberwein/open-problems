import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2776 : run (boxR T) 60 851968 1179648 65536 131072 155648 163840 0x30e090c383270c382421e0421c13900e4c30e0c393830e0c3930c38324e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2777 : run (boxR T) 60 983040 1179648 65536 131072 155648 163840 0x30e0c9038324c138130e70c3824301e01c39e084301e01c39c10c38327904c138300e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
