import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5205 : run (boxR T) 60 655360 786432 131072 262144 409600 417792 0x20908270138304e430e0c39e0c3830e430e0c39c30e0c390c38301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5206 : run (boxR T) 60 917504 786432 131072 262144 409600 417792 0x20908270824209e0830e430e0c39c0e0390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5207 : run (boxR T) 60 1179648 131072 131072 131072 409600 417792 0x1304e04c2093908270824c20907820907082409e430e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5208 : run (boxR T) 60 1114112 393216 65536 131072 409600 417792 0x102701e0421c1079082430e0c9c2107810c870e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
