import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3272 : run (boxR T) 60 655360 131072 131072 131072 245760 253952 0x30e0c390c3830e7041c0e090382783041e410703840e1e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3273 : run (boxR T) 60 589824 393216 65536 131072 245760 253952 0x20c39070c1381304e40e09e0842039c30e090c3830e79041c0e09038278130241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3274 : run (boxR T) 60 720896 327680 65536 65536 245760 253952 0x130e009324c139 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
