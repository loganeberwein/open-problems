import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4290 : run (boxR T) 60 327680 2031616 65536 65536 323584 327680 0x30e0c390830e70c8241e0380e430e0c39c320c90279041c107820c907041e7041c138107041e41304e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4291 : run (boxR T) 60 458752 1900544 65536 65536 319488 323584 0x30209e0c3908409c209027808270824209e70824209c2090782108270830e4209e40930e0824c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
