import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2546 : run (boxR T) 60 1703936 393216 131072 131072 131072 139264 0x2039080e70c824321e041c841321c107900e409c2108781070e7041c3832430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2547 : run (boxR T) 60 1966080 262144 131072 262144 131072 139264 0x203903270c10780907038324209e404e041c2090279e0c3830e409c3041e04c0390279038302409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2548 : run (boxR T) 60 1638400 589824 65536 65536 131072 139264 0x210704e04c39 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
