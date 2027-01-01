import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2570 : run (boxR T) 60 786432 1310720 262144 262144 131072 139264 0x203908270841e08240c38327021e021c079c101c380727b0841c10781300e09ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2571 : run (boxR T) 60 655360 1835008 131072 262144 131072 139264 0x108030e700c39e704200c39c030e79e04c138243209c130e09087b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
