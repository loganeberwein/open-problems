import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1909 : run (boxR T) 60 1900544 655360 65536 131072 65536 73728 0x30e01c079301c078070e41e0c383241304e04c139c30e104c138301e790830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1910 : run (boxR T) 60 2031616 655360 65536 131072 65536 73728 0x1304e04c079304c1380701e4e01c078070e4024c139c0701e0c3901304e79027 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1911 : run (boxR T) 60 1966080 917504 131072 131072 65536 73728 0x10701e041c1079030e1c1381304e701c0781304e41304e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
