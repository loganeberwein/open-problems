import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3832 : run (boxR T) 60 1507328 1966080 65536 131072 286720 294912 0x30e0c39080e70c832413041e0c079e08240e09c10c380e79041c0e0908783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3833 : run (boxR T) 60 1703936 1179648 131072 131072 286720 294912 0x930241e0830e409c30e0c90790c3830e70241c093830e09070c8241e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3834 : run (boxR T) 60 1638400 1441792 65536 131072 286720 294912 0x10870421e041c079082420c39c2090830e78108270421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
