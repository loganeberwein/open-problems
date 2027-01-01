import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3712 : run (boxR T) 60 1179648 1441792 131072 131072 278528 286720 0x10708421e0c10790421c2108783041e702409c382108702409e40902704209e08421c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3713 : run (boxR T) 60 1441792 1310720 131072 262144 278528 286720 0x30e0901c3830e70c380e4301e0c39e0421c10878070e4093024e041c1079c10870430e09e0c079024c0938107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
