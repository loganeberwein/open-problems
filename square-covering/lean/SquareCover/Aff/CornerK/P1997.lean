import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5275 : run (boxR T) 60 1114112 393216 65536 131072 417792 425984 0x1070e01c0790c3830e4209c1080e78320c90c830e7024320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5276 : run (boxR T) 60 1245184 393216 65536 131072 417792 425984 0x130e0c07903830e70430e0c39e01c8430e0c39c10c879082420c9c0e0c39082780e0390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
