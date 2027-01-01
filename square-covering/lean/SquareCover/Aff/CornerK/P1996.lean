import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5272 : run (boxR T) 60 786432 786432 262144 262144 417792 425984 0x108270824209e082420c9c20390c3830e7b0824209c2090380e7830e0c390c3830e70c3830e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5273 : run (boxR T) 60 1114112 131072 65536 131072 417792 425984 0x30e0c390c38270c830e430e09e08241c209079084c213830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5274 : run (boxR T) 60 1245184 131072 65536 131072 417792 425984 0x30e0c3904c138270c3830e430e09e0c38241c32090790841c2107830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
