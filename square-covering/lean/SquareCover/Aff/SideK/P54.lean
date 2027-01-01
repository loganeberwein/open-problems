import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p162 : run (boxS T true false) 60 4534272 3866624 36864 65536 18432 20480 0xc3830e430e0c39c0701e01c0790c138304e7830e0c390c3830e7041c1078107041e4304e0c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p163 : run (boxS T true false) 60 4608000 3702784 36864 32768 16384 18432 0xe0c39080e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
