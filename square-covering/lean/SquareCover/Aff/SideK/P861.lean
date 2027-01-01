import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2493 : run (boxR T) 60 786432 1572864 262144 524288 163840 172032 0x130e30c38e0813021e021c93084039e04039c0c879070321c3830e40139ec20c824130e0c39c090c3830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2494 : run (boxR T) 60 1114112 1179648 65536 131072 163840 172032 0x4e04c39390703830e4c30e0c93830e0c930e4e0138130e4c30e0c93830e0930e4c3021e021c93907 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2495 : run (boxR T) 60 1245184 1179648 65536 131072 163840 172032 0x4e0c39390790041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
