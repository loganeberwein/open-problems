import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3305 : run (boxR T) 60 327680 1245184 65536 65536 245760 253952 0x1070e041c390c830e70240e09e041c38090827041e41070e0824209c139c20c908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3306 : run (boxR T) 60 458752 1114112 65536 65536 245760 249856 0x213204c90107801e7041c10780708241e410720c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3307 : run (boxR T) 60 458752 1114112 65536 65536 249856 253952 0x20908704209e0824c08790209c20908780870841e7082421c38209070824e4204c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
