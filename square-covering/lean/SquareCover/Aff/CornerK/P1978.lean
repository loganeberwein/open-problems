import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5225 : run (boxR T) 60 1638400 589824 65536 65536 409600 417792 0x2090827038304e4209e080e4209c1304e04c107908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5226 : run (boxR T) 60 1638400 720896 65536 65536 409600 417792 0x13041e041c21079038304e701c80872413041e041c21079e0241c082780272413041e04c09079c20908241c027807279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
