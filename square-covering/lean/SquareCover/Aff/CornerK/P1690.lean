import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4473 : run (boxR T) 60 458752 1900544 65536 65536 335872 344064 0x30e0c390c380701e70830e430e01c39e01c3820c907041e41304e0c39c30e041c1390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4474 : run (boxR T) 60 458752 2031616 65536 65536 335872 344064 0x30e0c390c8070e70832420c9e01c0783041e410704e024209c090279c32041c1390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
