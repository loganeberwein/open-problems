import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2313 : run (boxR T) 60 1966080 393216 131072 131072 106496 114688 0x130107841e0c39041c1010787807041e7010724041c9c8107080e409e4041c901072701e041c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2314 : run (boxR T) 60 1703936 655360 131072 131072 106496 114688 0xc901c0780872430e0c39c07210c3830e780c13809304e701304e0c39e708240c3830e7030e0c39e030e0c39c0c383279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
