import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5401 : run (boxR T) 60 917504 1966080 131072 131072 425984 434176 0x30e0901c3830e7082430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5402 : run (boxR T) 60 1310720 1310720 262144 262144 425984 434176 0x13041e01c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5403 : run (boxR T) 60 1179648 1835008 131072 262144 425984 434176 0x70e041c3904c2108783041e70c38324082701e021c39e0804e41c2130c38240e09e041c2107903804e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5404 : run (boxR T) 60 1441792 1835008 131072 262144 425984 434176 0xe039082704c21078130841e40c39e0241c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
