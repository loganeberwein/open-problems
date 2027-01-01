import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2452 : run (boxR T) 60 917504 786432 131072 262144 122880 131072 0x30e0c39070824e0c82409c0900e7901072704c1027810827021e41e0408721c13b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2453 : run (boxR T) 60 1310720 262144 262144 262144 122880 131072 0x1070e032430e0c39c10c107830e7b080e4209c0e04c13902782090c810701e70209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2454 : run (boxR T) 60 1179648 655360 131072 131072 122880 131072 0x10c3841c0278080e700e0c39e70c38304e40827020c39e030e0c9c0c879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
