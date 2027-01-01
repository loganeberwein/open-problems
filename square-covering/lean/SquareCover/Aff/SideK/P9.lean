import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p34 : run (boxS T true false) 60 589824 524288 589824 524288 16384 24576 0x70e00c39c030e78087021e4c030e700c39e021c0793b0c38030e700c39e01c079300c39c030e780701e4ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p35 : run (boxS T true false) 60 1474560 524288 294912 524288 16384 24576 0x701e00c39c030e78087021e4c030e700c39e021c08793b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p36 : run (boxS T true false) 60 2064384 524288 294912 524288 16384 24576 0x701e00c39c030e780c387030e1e4c030e700c39e030e1c0c8793b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
