import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5398 : run (boxR T) 60 655360 1835008 131072 262144 425984 434176 0x2090c3830e708243209e01c078070e4108270421e0421c1079c30e0c39041c078070e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5399 : run (boxR T) 60 851968 1703936 65536 131072 425984 434176 0x107041e01c0790824301e0c39c20908278210c8704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5400 : run (boxR T) 60 983040 1703936 65536 131072 425984 434176 0x10c3830e70421e0421c107903824c30e0c390380e782090870c84209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
