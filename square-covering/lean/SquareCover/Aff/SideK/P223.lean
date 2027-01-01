import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p641 : run (boxS T true false) 60 4866048 3276800 147456 131072 32768 36864 0x107041e041c1079041c1078107041e708241c30e0c3908278209070c3830e4209e4107041e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p642 : run (boxS T true false) 60 4866048 3276800 147456 131072 36864 40960 0x107041e041c1079041c1078107041e708241c30e0c390380e78209070c3830e40e09e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
