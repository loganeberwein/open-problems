import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p120 : run (boxS T true false) 60 3981312 262144 147456 262144 16384 24576 0xe09e00879030c38324e70824209c38209070e4084c9e030c8324e00e039c2090c83279c070e01c3904c8132793 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p121 : run (boxS T true false) 60 3833856 786432 294912 262144 16384 24576 0x380e7800e1e70082780209e40e0390c83270824e0380e4320c9c2090279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
