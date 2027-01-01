import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3748 : run (boxR T) 60 1376256 131072 65536 131072 286720 294912 0x20908270832420c39e08421c0e090380e790380e40e09c20c390327820908270c380e430e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3749 : run (boxR T) 60 1507328 131072 65536 131072 286720 294912 0x107041e0c139041c210878107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3750 : run (boxR T) 60 1441792 393216 131072 131072 286720 294912 0x1070841e0c3904c1078107041e7038240e09c320c39080e7810708421e40e090870824209e041c210879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
