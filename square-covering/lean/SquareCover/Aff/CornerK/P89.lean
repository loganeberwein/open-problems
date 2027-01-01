import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p241 : run (boxS T true false) 60 4644864 3866624 73728 65536 0 4096 0x10704320c39e0c3830e430e0c39c30e0c390c078302039e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p242 : run (boxS T true false) 60 4571136 3801088 147456 131072 4096 8192 0x7041e0c102790409c09078090830e70830e4209e7041c10782090830e70830e4209e41320824c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p243 : run (boxS T true false) 60 4497408 3997696 73728 65536 0 4096 0x107038430e0c39e0c3830e430e0c39c30e0c390c0780270420c39e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
