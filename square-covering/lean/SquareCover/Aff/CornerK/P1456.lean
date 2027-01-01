import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3882 : run (boxR T) 60 1900544 196608 65536 65536 294912 303104 0x30e0c901c078070e7082430e0c39e0c824070e0c39c2090c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3883 : run (boxR T) 60 2031616 65536 65536 65536 294912 299008 0x107041e041c0e0c390790c3830e70c3830e41c30e0c390380e7830e0c39070c3832430e0c39e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
