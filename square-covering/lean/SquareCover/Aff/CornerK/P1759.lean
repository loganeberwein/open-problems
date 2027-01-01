import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4656 : run (boxR T) 60 720896 1703936 65536 131072 352256 360448 0xc908270409e0c830e4209c20908279082430e0c39c2090c830e7830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4657 : run (boxR T) 60 589824 1966080 65536 131072 352256 360448 0x130e0c390c832703241e0c380e430e0c39c320c39079041c10780c90270409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
