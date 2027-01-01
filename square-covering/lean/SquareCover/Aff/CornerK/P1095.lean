import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2936 : run (boxR T) 60 262144 262144 262144 262144 188416 196608 0x30e0390c8270c3830e4209e0824320c9c107b0c3830e4209c30e0c390827810704ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2937 : run (boxR T) 60 131072 655360 131072 131072 188416 196608 0x1027009e024209c09082790c3841c30e1381304e7009c07809087041e43213084e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2938 : run (boxR T) 60 131072 917504 131072 131072 188416 196608 0x3201390c3830e704c138130e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
