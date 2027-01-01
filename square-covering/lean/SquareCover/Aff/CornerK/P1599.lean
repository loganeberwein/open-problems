import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4242 : run (boxR T) 60 589824 851968 65536 65536 319488 327680 0xe0390c3830e70c3830e4301e0c079e03830e430e0c39c30e0c3901c107807041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4243 : run (boxR T) 60 589824 983040 65536 65536 319488 327680 0x1082708240e039e04209c2090380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4244 : run (boxR T) 60 720896 917504 65536 131072 319488 327680 0x7041e01c107904209c20903830e7810c8327082430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
