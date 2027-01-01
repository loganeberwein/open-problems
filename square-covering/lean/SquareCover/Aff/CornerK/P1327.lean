import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3557 : run (boxR T) 60 1703936 786432 131072 262144 270336 278528 0x9070241e084209c108790c381304e70241c107810870421e430e04c139e0830e4209c20c390827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3558 : run (boxR T) 60 1966080 786432 131072 262144 270336 278528 0x20c39070830e41e0824209c209082790381304e708241c090782090827084209e430e04c139e08243209c20390827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
