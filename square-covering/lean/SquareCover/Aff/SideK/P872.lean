import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2529 : run (boxR T) 60 1572864 524288 524288 524288 188416 196608 0x701e0830e41c0c3907b0c380907024ee0c3830ec3203bb08093024ec03930830e4e024c093b820cb082ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2530 : run (boxR T) 60 262144 1572864 262144 524288 188416 196608 0x70e0c3b0c80ee080c870e0c90321382130e70320c9ec0e04209c13bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
