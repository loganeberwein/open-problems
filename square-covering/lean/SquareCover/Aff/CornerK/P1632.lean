import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4323 : run (boxR T) 60 1900544 2031616 65536 65536 319488 327680 0x701e0c390c380701e701c07830e430e01c079e0c38304e40701e0c39c20c901c07830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4324 : run (boxR T) 60 2031616 1900544 65536 65536 319488 327680 0x30e0c390c38270830e4209e0c1380701e420c39c1304e01c1027903830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
