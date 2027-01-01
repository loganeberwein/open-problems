import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3148 : run (boxR T) 60 196608 65536 65536 65536 229376 237568 0x3041e0390c10780e704c383041e4320c1079e0c3830e4209c1304e01c0790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3149 : run (boxR T) 60 196608 196608 65536 65536 229376 237568 0x1070421e0c390c107813041e701c8070e41070e0841c1079e08430e09c2101c078279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
