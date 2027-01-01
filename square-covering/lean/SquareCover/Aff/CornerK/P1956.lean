import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5169 : run (boxR T) 60 393216 1703936 131072 131072 401408 409600 0x32090c8327041e032430e0c9c0279041c3830e4130e039c0c90c827830e093082421e70c3824072041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5170 : run (boxR T) 60 393216 1966080 131072 131072 401408 409600 0x30e0c90c3832708421e08421c390c38243209c210781070e704c3832430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
