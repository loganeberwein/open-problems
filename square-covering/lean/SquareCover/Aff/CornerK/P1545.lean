import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4105 : run (boxR T) 60 720896 458752 65536 65536 311296 319488 0x1070824e04209c21390c3830e70c3830e430e0c39e04209c3810870e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4106 : run (boxR T) 60 917504 131072 131072 131072 311296 319488 0x107080e4209e041c0e0390827904c38130e700e41c30e0c3907830e0c39070c3830e4209e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
