import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2455 : run (boxR T) 60 1179648 917504 131072 131072 122880 131072 0x393907020c3907830e0c3930c3832421e4107041e01079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2456 : run (boxR T) 60 1441792 655360 131072 131072 122880 131072 0xc3870e0c903830e4c30e0c393830e0c3930c3830e41e70430e0c3930c3830e41e0c383241c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2457 : run (boxR T) 60 1441792 917504 131072 131072 122880 131072 0x1072041c13901327041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
