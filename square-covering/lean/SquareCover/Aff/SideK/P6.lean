import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p21 : run (boxS T false false) 60 1835008 524288 262144 524288 16384 24576 0xc3827030e09e0840c39c21030e7810c380701e70430e01c079e4c209030e708240c39e0430e01c079c10c380701e793b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p22 : run (boxS T false false) 60 1310720 524288 262144 524288 24576 32768 0x101c07830e7040701e0c39e030e4c0c393830e0930c380e4e4c0c393030e4e0c3830e4c30e0c39393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
