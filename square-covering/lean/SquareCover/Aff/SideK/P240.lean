import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p691 : run (boxS T true true) 60 294912 3833856 294912 294912 16384 24576 0x107041e0241c0907907041c0824209e020908279013804e780907020908278080e42039e404e0139e408241e0209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p692 : run (boxS T true true) 60 294912 4423680 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107040209e008279e041c100827802039e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
