import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2481 : run (boxR T) 60 131072 1835008 131072 262144 122880 131072 0x1070e0421c10790830e41c0c390781070e70c380870421e40c3907030e41e0c39e0c8130e41c30e0907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2482 : run (boxR T) 60 393216 1703936 131072 131072 122880 131072 0x2090078701380e4209c1380e039082704c81324e4209082720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2483 : run (boxR T) 60 327680 1900544 65536 65536 122880 126976 0x210027870824209c8209082704e420902720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
