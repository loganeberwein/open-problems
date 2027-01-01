import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2477 : run (boxR T) 60 786432 1572864 262144 524288 155648 163840 0x32308e00c39c032780c870e0c39004e70c824130e0c39ec027009e030e0c39c10c827bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2478 : run (boxR T) 60 1114112 1179648 65536 131072 155648 163840 0x301e0c9304039e00e0c39c0c8793 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2479 : run (boxR T) 60 1245184 1179648 65536 131072 155648 163840 0x4e4e004e4c130e0c3939303830e4c321383213009e4e04c38324c321381301e4c0270e0c93907 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
