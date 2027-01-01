import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3837 : run (boxR T) 60 1900544 1441792 65536 131072 286720 294912 0x210c3827082430e09e04209c1087901c07830e430e04c39c070e0c390c3830e7830e090c3830e7082430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3838 : run (boxR T) 60 2031616 1441792 65536 131072 286720 294912 0x10827084209e0421c1082790c3830e4320c39c30e0c39038070e782090c3830e703824301e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
