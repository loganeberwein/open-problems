import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4020 : run (boxR T) 60 1638400 983040 65536 65536 303104 311296 0x70e01c079041c381087041e70830e420c9e0c07830e4304e039c1070e0c1079041c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4021 : run (boxR T) 60 1769472 917504 65536 131072 303104 311296 0x30e0390c38270c107830e413041e0c39e041c0e090382790c382430e09c3041e0c390c107830e78107038240e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
