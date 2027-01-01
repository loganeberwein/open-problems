import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2737 : run (boxR T) 60 1310720 262144 262144 262144 434176 442368 0x30e0c3841304e01c079c30e104c1380701e7b0824c20390380e7830e104c380701e708430e01c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2738 : run (boxR T) 60 1310720 786432 262144 262144 434176 442368 0x701e04c09027b010827021ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2739 : run (boxR T) 60 1835008 524288 262144 524288 434176 442368 0x230c38e08210830e708430e0c39ec30e08430e01c079c30e104c1380701e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
