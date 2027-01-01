import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p923 : run (boxS T true true) 60 3833856 9142272 294912 294912 40960 49152 0x1083000908279e70810724072041c9c81072041c9041c810727241072041c9041c8107272041c8107241072041c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p924 : run (boxS T true true) 60 4423680 8847360 294912 589824 40960 49152 0x10830e70420c39e0c381304e41c30e04c13907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
