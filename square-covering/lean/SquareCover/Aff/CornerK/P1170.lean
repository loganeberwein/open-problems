import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3134 : run (boxR T) 60 196608 1441792 65536 131072 221184 229376 0x3038240e1e0c107904209c2102780827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3135 : run (boxR T) 60 393216 1179648 131072 131072 221184 229376 0x209082704e0824209c1027901c07807041e7084209c21082781070421e4210827041e04209c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3136 : run (boxR T) 60 393216 1441792 131072 131072 221184 229376 0x304209e0c10827904209c0e09082782107082421e7082421c38209070e41070e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
