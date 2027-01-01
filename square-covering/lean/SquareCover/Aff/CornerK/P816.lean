import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2177 : run (boxR T) 60 2031616 131072 65536 131072 90112 98304 0x30e0c39301c0780701e4e0c3830e4c301e0c39390380e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2178 : run (boxR T) 60 1966080 393216 131072 131072 90112 98304 0xe0c3930c3830e4e0c381304e4c30e04c39390c38270c3830e4c30e0c3938130e0c3930c3830e40e0c39e4301e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2179 : run (boxR T) 60 1703936 655360 131072 131072 90112 98304 0x30e0c390c380e708421c10781308421e421087041e0c2139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
