import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5307 : run (boxR T) 60 393216 1703936 131072 131072 417792 425984 0x30e0c10790c3830e704c107809070824209e43041e041c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5308 : run (boxR T) 60 393216 1966080 131072 131072 417792 425984 0x3041e041c090790c3813041e7041c20908278203908270c3830e40e0c39e410702409e082409c0e0c908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5309 : run (boxR T) 60 655360 1179648 131072 131072 417792 425984 0x13084e04c10790827082421c2108278107041e404e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
