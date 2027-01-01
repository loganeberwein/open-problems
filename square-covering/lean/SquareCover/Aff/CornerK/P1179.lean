import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3159 : run (boxR T) 60 655360 131072 131072 131072 229376 237568 0x10720c390132701e0c8324320c9c0790c380c9070241e70409c102780701e430e0241c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3160 : run (boxR T) 60 655360 393216 131072 131072 229376 237568 0x70824209e0c2108279082430e0c9c209382108270824209e70824c820908272430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
