import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4062 : run (boxR T) 60 917504 1310720 131072 262144 303104 311296 0x20c39082703830e430e039e082401e039c0870824209e0c08279041c138107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4063 : run (boxR T) 60 589824 1703936 65536 131072 303104 311296 0x108708240e039e041c20908279082401e09c0241e00279041c138107041e782090827008780e407041e021079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4064 : run (boxR T) 60 720896 1703936 65536 131072 303104 311296 0x301e0c390c10783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
