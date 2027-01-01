import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3044 : run (boxR T) 60 327680 1114112 65536 65536 204800 212992 0x2039080e700e4c0e0c393830e0c3930c84e430e0c9e0c03938038324e43209c320c930e0c079079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3045 : run (boxR T) 60 327680 1245184 65536 65536 204800 212992 0x20903830e708430e01c9e08400e7021e03209c39c10c879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
