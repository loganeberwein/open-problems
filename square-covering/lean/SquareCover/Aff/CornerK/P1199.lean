import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3210 : run (boxR T) 60 393216 917504 131072 131072 237568 245760 0xe0390c3830e70c83241e038430e039c320c9082790c83241c38320c908270e70841c0907813080e421e4130e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3211 : run (boxR T) 60 655360 131072 131072 131072 237568 245760 0x30e00c9324c1390c3830e70c3813024e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3212 : run (boxR T) 60 589824 393216 65536 131072 237568 245760 0x70421e0c390841c0e090278087040e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
