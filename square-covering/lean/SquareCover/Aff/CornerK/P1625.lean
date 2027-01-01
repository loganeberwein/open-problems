import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4306 : run (boxR T) 60 1310720 1310720 262144 262144 319488 327680 0x320c390832708421e0c82430e09c2090827b0841c1078108270840e039ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4307 : run (boxR T) 60 1179648 1703936 131072 131072 319488 327680 0x30e04c39038270c13830e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4308 : run (boxR T) 60 1179648 1966080 131072 131072 319488 327680 0x30e0908270c830e409e041c209087904c381070241e708409c210827820908327082421e41070841e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
