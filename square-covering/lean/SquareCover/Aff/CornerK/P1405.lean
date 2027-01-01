import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3753 : run (boxR T) 60 1441792 655360 131072 131072 286720 294912 0x1070421e0c39041c21087830e7038240e09c320c390c830e7810708421e40e09038270c830e4320c39e041c210879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3754 : run (boxR T) 60 1441792 917504 131072 131072 286720 294912 0x10708421e0c39041c2107830e7038240e09c320c390c80e7810708421e40e090382708242039e041c210879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
