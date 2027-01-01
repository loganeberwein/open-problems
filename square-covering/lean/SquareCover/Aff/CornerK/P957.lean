import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2566 : run (boxR T) 60 262144 1310720 262144 262144 131072 139264 0x41e010790c10783041e7041e0c8324320c9c3b041c2108278304209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2567 : run (boxR T) 60 131072 1835008 131072 262144 131072 139264 0x13204c90c381030e700c39e702430e00c39c030e79e04c13830e421c1302430e1e0c139087b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
