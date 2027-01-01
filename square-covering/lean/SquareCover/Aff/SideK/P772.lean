import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2233 : run (boxR T) 60 262144 262144 262144 262144 98304 106496 0x10c830e7041e0c3830e41c093b041c3204c39082781304ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2234 : run (boxR T) 60 131072 786432 131072 262144 98304 106496 0x10704084209e0108279e04039c0824320c9e02090c827901c209078070c3830e409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2235 : run (boxR T) 60 393216 786432 131072 262144 98304 106496 0x70e01c079041c8102727041e08241c382090270e40c9c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
