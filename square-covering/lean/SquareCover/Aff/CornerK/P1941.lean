import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5130 : run (boxR T) 60 131072 917504 131072 131072 401408 409600 0x13041e04c10790c0380e78300e0c39e701c082781070209e420390c3830e70c3830e4321e03830e430e0c9c30e0c939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5131 : run (boxR T) 60 327680 655360 65536 131072 401408 409600 0x3930c3830e4039e03830e41c30e0c390107813024039e790430e0c39c30e0c0790c832780e0390870c1381304e421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
