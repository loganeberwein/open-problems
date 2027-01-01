import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5343 : run (boxR T) 60 786432 786432 262144 262144 425984 434176 0x108270824209e0824209c20903830e7b0824209c209080e7830e0c390c3830e70c3830e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5344 : run (boxR T) 60 1114112 65536 65536 65536 425984 434176 0x30e01c390421c108781304e70c3830e410870421e04c139e0c3830e421c30e0c90879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5345 : run (boxR T) 60 1114112 196608 65536 65536 425984 434176 0x2090830e7082420c9e082430e0c39c2090c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
