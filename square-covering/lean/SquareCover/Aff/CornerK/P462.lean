import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1237 : run (boxS T true true) 60 4423680 6193152 294912 294912 0 8192 0x41c10790107041e70209082781070107802409e4041e0090279e40824209e041c041e00902790107802409e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1238 : run (boxS T true true) 60 4423680 6782976 294912 294912 0 8192 0x41c10790107041e70209082781070107802409e4041e0090279e40824209e041c041e00902790107802409e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
