import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4030 : run (boxR T) 60 327680 1441792 65536 131072 303104 311296 0x2090827082409e0824209c20908279041c10380e7810708240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4031 : run (boxR T) 60 458752 1441792 65536 131072 303104 311296 0x20908270824209e0c830e4209c20c39082790241c10782090708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
