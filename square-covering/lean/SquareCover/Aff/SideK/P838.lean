import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2419 : run (boxR T) 60 1769472 1245184 65536 65536 131072 135168 0x93084e70409304e0c39e030e01c9c0c87907030e0c9c078324030e4c32139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2420 : run (boxR T) 60 1769472 1245184 65536 65536 135168 139264 0x30e0c03939070009e4c00e70321e0c907807210130e70130e0c39e4e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2421 : run (boxR T) 60 1703936 1441792 131072 131072 131072 139264 0x90721009c087870382421e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
