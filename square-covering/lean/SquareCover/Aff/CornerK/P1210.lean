import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3240 : run (boxR T) 60 327680 1114112 65536 65536 237568 245760 0x210704e04c10790c3804e70c38070e4320c39e0c3832430e0c39c304e0390c13830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3241 : run (boxR T) 60 327680 1245184 65536 65536 237568 241664 0x701e0c390c380e708421c090780704e4209070241e04c2139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3242 : run (boxR T) 60 327680 1245184 65536 65536 241664 245760 0x20907082409e0841c2108279082421c0907810708421e704c8090270e430e0241c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
