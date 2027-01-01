import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2928 : run (boxR T) 60 851968 1245184 65536 65536 184320 188416 0xe0c39070c381303240e0c39e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2929 : run (boxR T) 60 983040 1179648 65536 131072 180224 188416 0x30e0c0e0039390790c383041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2930 : run (boxR T) 60 917504 1441792 131072 131072 180224 188416 0x20390430e0c39c082780c3830e700e0c39e70c078070e4080e704209e04321c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
