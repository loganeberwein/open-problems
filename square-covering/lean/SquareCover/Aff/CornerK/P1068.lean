import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2857 : run (boxR T) 60 917504 655360 131072 131072 172032 180224 0x902701078240e1e08421c0c39079041c21087821087041e7080e41c0e0c3907830e0c3930c3830e4e4107041e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2858 : run (boxR T) 60 851968 917504 65536 131072 172032 180224 0x901c0782702430e1e0c3841c30e10790c82430e0c39070c84e0c841c079c210c38070e78101c07807270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
