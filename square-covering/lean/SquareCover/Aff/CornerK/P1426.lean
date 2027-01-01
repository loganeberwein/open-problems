import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3805 : run (boxR T) 60 458752 1638400 65536 65536 290816 294912 0x30e0390c210827830209e7040e039c30e0c390c830e78103870380e430e0c39e42090827041e0c80e4209c20c9079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3806 : run (boxR T) 60 458752 1769472 65536 65536 286720 294912 0x2090380e70c3830e407040e039e0c1079e0824209c0e0390c07830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
