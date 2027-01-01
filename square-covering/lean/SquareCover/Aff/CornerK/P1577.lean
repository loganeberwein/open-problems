import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4182 : run (boxR T) 60 458752 2031616 65536 65536 311296 319488 0x2090380e70c3830e43040e1e0c1079e08240e09c0e0390c078301e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4183 : run (boxR T) 60 655360 1179648 131072 131072 311296 319488 0x1304e0824c1390c3830e704c1381304e40701e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4184 : run (boxR T) 60 589824 1441792 65536 131072 311296 319488 0x320c9027082409e0c3830e420c9c20908279041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
