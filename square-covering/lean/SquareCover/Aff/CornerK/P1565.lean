import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4154 : run (boxR T) 60 1900544 851968 65536 65536 311296 319488 0x30e0390c3830e7041c13830841e41070e0c139e03830e4209c30e0c390c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4155 : run (boxR T) 60 1900544 983040 65536 65536 311296 319488 0x107041e01c0790c138304e70421c078301e4209027041e041c10879e0c82430e0c39c30e0390c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
