import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2071 : run (boxR T) 60 720896 655360 65536 131072 81920 90112 0xe10c13830e7082430e0c39e021c20901c07801e79080e4209c09027810870c3830e420c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2072 : run (boxR T) 60 655360 917504 131072 131072 81920 90112 0x304209e0c10387901c10827830384209e7041c3810870e430e0824209c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
