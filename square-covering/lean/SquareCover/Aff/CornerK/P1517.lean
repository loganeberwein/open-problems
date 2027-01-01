import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4032 : run (boxR T) 60 65536 1638400 65536 65536 303104 307200 0x704209e0c10827904209c209082782090827082421e7082430e039c2090782090827084e421304e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4033 : run (boxR T) 60 65536 1638400 65536 65536 307200 311296 0x3041e041c10790c107807082409e704209c20390827820908270c3830e421e4209070e0824c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
