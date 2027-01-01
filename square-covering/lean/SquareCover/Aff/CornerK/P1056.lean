import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2825 : run (boxR T) 60 589824 1179648 65536 131072 163840 172032 0x3009e0421c090382790c830e4209c0e0c3904c82781082703824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2826 : run (boxR T) 60 720896 1179648 65536 131072 163840 172032 0xc3832701e0243209c10879030e41c30e0c3907830e0c3930c824e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2827 : run (boxR T) 60 655360 1441792 131072 131072 163840 172032 0x10830e7040c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
