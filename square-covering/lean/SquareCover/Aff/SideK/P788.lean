import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2281 : run (boxR T) 60 131072 786432 131072 262144 106496 114688 0x107007801e40824209e020908279e041c0824209e020908327904c1381070824e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2282 : run (boxR T) 60 393216 786432 131072 262144 106496 114688 0x320c901c810727041e0380930e41c2107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2283 : run (boxR T) 60 786432 262144 262144 262144 106496 114688 0x30e0c3903830e70c3832430e0c39e030e0c079c100727b0430e0c39c090c3830e781070409ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
