import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4115 : run (boxR T) 60 720896 720896 65536 65536 311296 319488 0x30e0390c3830e701c10783041e4070841e01c1079e0380e430e0c39c3041e0c107901c107807041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4116 : run (boxR T) 60 589824 851968 65536 65536 311296 319488 0x30e0c390c3830e70c3830e407041e01c10879e0c3830e4301e0c079c30e0c3901c1380704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4117 : run (boxR T) 60 589824 983040 65536 65536 311296 319488 0x1082708240e039e04209c20903830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
