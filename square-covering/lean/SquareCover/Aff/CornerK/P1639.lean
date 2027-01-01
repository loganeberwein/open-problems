import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4342 : run (boxR T) 60 851968 458752 65536 65536 327680 335872 0xe039080e70c3830e4301e0c1079e0c3830e430e0c39c30e0c390c078301e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4343 : run (boxR T) 60 983040 393216 65536 131072 327680 335872 0x308241e04c20900e790c10783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4344 : run (boxR T) 60 589824 589824 65536 65536 327680 331776 0x20390c83270841e0380e4209c20907904c138130e701c38070e410704e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
