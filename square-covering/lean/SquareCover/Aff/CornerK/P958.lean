import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2568 : run (boxR T) 60 393216 1703936 131072 131072 131072 139264 0x30e03900827801e7038009e430e039c13804e01390380e704e4209082720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2569 : run (boxR T) 60 393216 1966080 131072 131072 131072 139264 0x908030e7040c39e7002783024209e4080e7082420c9e0401e0c0879c3201c9009c820908270e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
