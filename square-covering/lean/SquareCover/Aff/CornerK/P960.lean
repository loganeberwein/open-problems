import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2572 : run (boxR T) 60 917504 1835008 131072 262144 131072 139264 0x90c38030e700c39e7081304e430e00c39c1030e79e030e430e1c0c90c38781304e430e09c090c38704e04c390c38327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2573 : run (boxR T) 60 1179648 1179648 131072 131072 131072 139264 0xc87210c3830e4c30e0c393830e0c39070c8240e0c39e701c380e430e0c900e708430e0c39e0430e0c39c10c383279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
