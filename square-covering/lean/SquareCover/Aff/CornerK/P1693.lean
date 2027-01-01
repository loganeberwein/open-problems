import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4479 : run (boxR T) 60 720896 1769472 65536 65536 335872 344064 0x13040e1e03901c21078304e7080e430e09c20c390278087082421e42130e04c39e08240e1c07041e00790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4480 : run (boxR T) 60 589824 1900544 65536 65536 335872 339968 0x7021e04c1390209c30e09082780708241e70824209c2090278090c38270830e43209e432090704e08241c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
