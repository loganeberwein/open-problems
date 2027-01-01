import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2114 : run (boxR T) 60 1835008 1572864 262144 524288 73728 81920 0x30e01c07830e04c139030e70c381304e40c39ec0701e0c381304e40c39c30e04c139030e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2115 : run (boxR T) 60 262144 262144 262144 262144 81920 90112 0x3204c90827041e04c38108327041e4209c320c3907b00e41c0708241e0c320c3902790c38130e7810708241ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
