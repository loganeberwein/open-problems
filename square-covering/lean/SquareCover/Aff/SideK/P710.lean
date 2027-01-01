import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2047 : run (boxR T) 60 1441792 131072 131072 131072 73728 81920 0x7210824c30e0c3938130c380e4e70430e0c3930c830e409e0c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2048 : run (boxR T) 60 1441792 393216 131072 131072 73728 81920 0x20904c1078107041e70c09027830e4107024039e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2049 : run (boxR T) 60 1114112 655360 65536 131072 73728 81920 0x10870840e09e041c10279041c10781070241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2050 : run (boxR T) 60 1245184 589824 65536 65536 73728 81920 0x130e02409c81300e409e4321c0c9079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2051 : run (boxR T) 60 1212416 720896 32768 65536 73728 77824 0xc9010727 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
