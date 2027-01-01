import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p18 : run (boxS T false false) 60 524288 1572864 524288 524288 57344 65536 0xc903272032401c9cb2 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p19 : run (boxS T false false) 60 1310720 262144 262144 262144 16384 24576 0x209030e708240c39e0430e01c079c10c380701e79308240c39c209030e7810c380701e70430e01c0879e4e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p20 : run (boxS T false false) 60 1310720 786432 262144 262144 16384 24576 0xc3827030e09e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
