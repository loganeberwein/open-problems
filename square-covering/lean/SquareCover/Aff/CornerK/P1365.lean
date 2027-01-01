import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3651 : run (boxR T) 60 2031616 65536 65536 65536 278528 282624 0x10380e7030e0c9e030e0c39c0c87904c2093820930824e701c3830e40e0c390270c8324209e0c3830e4209c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3652 : run (boxR T) 60 1998848 65536 32768 65536 282624 286720 0xc3832701e0321c39080e41c30e0c3902780e039070c3830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
