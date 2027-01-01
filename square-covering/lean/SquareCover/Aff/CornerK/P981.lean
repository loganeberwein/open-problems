import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2628 : run (boxR T) 60 1703936 131072 131072 131072 139264 147456 0x30e0c1079083041e7041c21078210870e413041e08421c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2629 : run (boxR T) 60 1703936 393216 131072 131072 139264 147456 0xe041c0390279038302409e702409c0e0c90878209087041e4090708421e08421c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2630 : run (boxR T) 60 1966080 262144 131072 262144 139264 147456 0x1070824209e0c3830e41c320c390827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2631 : run (boxR T) 60 1638400 589824 65536 65536 139264 147456 0x20390270138107240e04c9e0c3832430e09c21079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
