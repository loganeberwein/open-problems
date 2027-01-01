import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2028 : run (boxR T) 60 1835008 1572864 262144 524288 65536 73728 0x20810c380701e70430e01c079ec20430e01c079c10c380701e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2029 : run (boxR T) 60 131072 262144 131072 262144 73728 81920 0x304e04c1390704c30e0139082781302093808241e420c39e4304e01c139e0832420c9c20907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
