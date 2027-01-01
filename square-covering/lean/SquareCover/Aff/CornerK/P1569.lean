import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4163 : run (boxR T) 60 65536 1769472 65536 65536 311296 319488 0x30e0c390830e70c383041e430e0c39e0c3830e430e0c139c107041e01c107904c10781070241e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4164 : run (boxR T) 60 196608 1703936 65536 131072 311296 319488 0x30e0c390c830e70c3830e4209e0c3830e430e0c39c30e0c390c3830e790824209c2090827820c90827080e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
