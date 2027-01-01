import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2859 : run (boxR T) 60 983040 851968 65536 65536 172032 176128 0x32090383041e4c1070e0c3907830e0c39070c841e708430e0c90701e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2860 : run (boxR T) 60 983040 851968 65536 65536 176128 180224 0x70039e02039c0c8790138093083024e4e7030e1c1078324203930c107830e41e04c3830e41c30e0c9079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2861 : run (boxR T) 60 983040 983040 65536 65536 172032 180224 0x39080e70c1078324070421e0c9e04c38243209c30e10879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
