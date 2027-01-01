import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4597 : run (boxR T) 60 1769472 1966080 65536 131072 344064 352256 0x107080e40e039e080e42039c30e0c90c38327904209c0e013903830e782039080e70c3830e43041e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4598 : run (boxR T) 60 1900544 1703936 65536 131072 344064 352256 0x10830e70420c39e0830e430e09c20c390c3827901c0781304e430e09c30e04c1390827820907082409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
