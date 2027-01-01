import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2148 : run (boxR T) 60 1966080 1310720 131072 262144 81920 90112 0x209080c393030e4e708242030e4c0c3939e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2149 : run (boxR T) 60 1835008 1835008 262144 262144 81920 90112 0xe01c07b0c10781070421ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2150 : run (boxR T) 60 262144 262144 262144 262144 90112 98304 0x20c907041e0c3830e41c30e0c3907b041c30e0c1390827830e0c3908270c3830e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
