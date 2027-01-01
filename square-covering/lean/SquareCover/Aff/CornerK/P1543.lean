import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4100 : run (boxR T) 60 458752 851968 65536 65536 311296 319488 0x70e01c1390c3830e70c8324320c9e01c3830e430e0c39c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4101 : run (boxR T) 60 458752 983040 65536 65536 311296 319488 0x20390c3830e70c3830e4320c9e0380e430e0c39c30e0c390c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4102 : run (boxR T) 60 655360 131072 131072 131072 311296 319488 0x2090827084209e0824209c1082790c1381304e7041c1078107041e41304e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
