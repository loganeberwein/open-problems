import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5341 : run (boxR T) 60 983040 131072 65536 131072 425984 434176 0x20908270c380e4209e0824320c39c2090832790c3830e40701e0c39c30e0c3901c07830e7830e090870c382421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5342 : run (boxR T) 60 917504 393216 131072 131072 425984 434176 0x30e0c390c824209c08278209082704209e70c3830e4070e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
