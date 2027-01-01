import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4512 : run (boxR T) 60 327680 655360 65536 131072 344064 352256 0x2090827041e0824209c1079041c107820907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4513 : run (boxR T) 60 458752 589824 65536 65536 344064 352256 0x30e0c390c83270824209e0c3830e4320c9c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4514 : run (boxR T) 60 458752 720896 65536 65536 344064 352256 0x30e0c3901c3830e70c3830e4320c9e0c078070e4130e04c39c30e0c390c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
