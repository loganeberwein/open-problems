import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3895 : run (boxR T) 60 196608 1507328 65536 65536 294912 299008 0x30e0c0279009c2090827808270824209e70824209c209087820908270824e420930e0824c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3896 : run (boxR T) 60 196608 1507328 65536 65536 299008 303104 0x30e0c390c0783082409e704209c2090827808270824209e4090270e082421c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
