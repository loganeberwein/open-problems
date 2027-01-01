import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3108 : run (boxR T) 60 720896 131072 65536 131072 221184 229376 0x2090c8270824e084209c10790c832420c39c10830e7832090c383270430e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3109 : run (boxR T) 60 655360 393216 131072 131072 221184 229376 0x3021e09021c2090827808421e70824209c1382107041e4132041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3110 : run (boxR T) 60 851968 131072 65536 131072 221184 229376 0x30e0c3908420c39c041e007903824209c2102780382704321e7810c38704301e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
