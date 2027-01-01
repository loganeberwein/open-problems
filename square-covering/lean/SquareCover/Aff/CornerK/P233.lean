import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p630 : run (boxS T true false) 60 5455872 2752512 147456 131072 4096 8192 0x7041e080e409c0907904c80932704c84e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p631 : run (boxS T true false) 60 5382144 2949120 73728 65536 0 4096 0xe0c390c3830e70c38324e01c10780327032409e4132024c9c32024c939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p632 : run (boxS T true false) 60 5382144 3080192 73728 65536 0 4096 0x1080e7080e430e0c39e0c3830e430e0c079c30e0c07901c13810327032409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
