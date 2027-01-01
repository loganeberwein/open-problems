import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p616 : run (boxS T true false) 60 5160960 3276800 147456 131072 24576 28672 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p617 : run (boxS T true false) 60 5160960 3276800 147456 131072 28672 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p618 : run (boxS T true false) 60 5160960 3538944 147456 131072 24576 28672 0x107041e041c1079041c1078107041e7041c2090781070380e41e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
