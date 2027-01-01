import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2724 : run (boxR T) 60 262144 1835008 262144 262144 425984 434176 0xe03b024039c0e0c90c38327803900e70c0783243041e0c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2725 : run (boxR T) 60 786432 1572864 262144 524288 425984 434176 0x20c3b0e0c1078c1087021e04c209027bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2726 : run (boxR T) 60 1572864 1572864 524288 524288 425984 434176 0xb082e0209c38130ec0cbb04c21382c130e0c3b80ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2727 : run (boxR T) 60 131072 262144 131072 262144 434176 442368 0x20907024e082409c2093930409e0420079c200790c3802700e40c079e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
