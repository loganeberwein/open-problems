import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3970 : run (boxR T) 60 589824 393216 65536 131072 303104 311296 0x30e0c3908270824209e0c8324209c2090827908241c107820907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3971 : run (boxR T) 60 720896 327680 65536 65536 303104 311296 0x30e0c3908270824209e0c8324209c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3972 : run (boxR T) 60 720896 458752 65536 65536 303104 311296 0x130e04c390c3830e70c3830e430e0c39e04c38130e430e0c39c30e0c390c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
