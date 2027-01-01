import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2299 : run (boxR T) 60 917504 917504 131072 131072 106496 114688 0x70421e0c900e4c0e0c3908278321308421e70421c810701e4320c9027084e0824209c0900e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2300 : run (boxR T) 60 1179648 262144 131072 262144 106496 114688 0x930830e4e0c384c107930384c0780701e40e1e030e0c39c0e03901c07830409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
