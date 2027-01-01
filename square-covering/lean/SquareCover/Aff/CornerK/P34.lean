import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p95 : run (boxS T true false) 60 4349952 131072 73728 131072 0 4096 0x30e0c3901c078030e700c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p96 : run (boxS T true false) 60 4276224 131072 147456 131072 4096 8192 0x32104c13830e70038784130c3830e4e0c0270e0209c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p97 : run (boxS T true false) 60 4276224 393216 147456 131072 0 8192 0x701e040c39c103279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p98 : run (boxS T true false) 60 4571136 131072 147456 131072 0 8192 0x30e104c13830e70c3841304e0c39e0c3830e40701e00c39c030e79c30e0c3901c078030e700c39e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p99 : run (boxS T true false) 60 4571136 393216 147456 131072 0 8192 0x701e040c39c1030e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
