import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2259 : run (boxR T) 60 589824 1900544 65536 65536 98304 106496 0x90270e08421c390241c820908270e72010780409e4087041e0090279c20c939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2260 : run (boxR T) 60 589824 2031616 65536 65536 98304 106496 0xe0390409c380e7024e00784041e1c20c9083279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2261 : run (boxR T) 60 720896 1966080 65536 131072 98304 106496 0x1000878787 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2262 : run (boxR T) 60 917504 1835008 131072 262144 98304 106496 0x9070e081072409c390c81327082421e041c107830e430e04c139c107041e0c390c381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
