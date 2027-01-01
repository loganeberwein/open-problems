import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p23 : run (boxS T false false) 60 1835008 524288 262144 524288 24576 32768 0x101c07830e7040701e0c39e030e4c0c393830e0930c3824e4c0c393030e4e0c3824c30e09393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p24 : run (boxS T false false) 60 1572864 524288 524288 524288 32768 40960 0x210c38087021e708430e021c0879e308430e021c08279c210c3808270209e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p25 : run (boxS T false false) 60 1572864 524288 524288 524288 40960 49152 0x20901304e70c382404c139e30c382404c139c30e0901304e78e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
