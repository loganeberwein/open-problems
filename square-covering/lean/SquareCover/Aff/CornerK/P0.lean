import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p0 : run (boxS T false false) 60 131072 131072 131072 131072 0 4096 0x30e0c390209c08278082702039e70c2090827830380e40e039e4038270824320c9e020c39c0e0390c0783009e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1 : run (boxS T false false) 60 131072 131072 131072 131072 4096 8192 0x30e0c3904c21381304e704209c81082724209320824c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
