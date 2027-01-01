import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p24 : run (boxS T false false) 60 131072 1441792 131072 131072 0 8192 0x30e0390c380e7041c832410720c9e0380e40e039c30824209e0c0e0390380e790c2090827830380e40e039e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p25 : run (boxS T false false) 60 393216 1310720 131072 262144 0 8192 0x3041e0c10790c10783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
