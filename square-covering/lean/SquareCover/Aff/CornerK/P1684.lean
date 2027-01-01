import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4457 : run (boxR T) 60 2031616 393216 65536 131072 335872 344064 0x320c90c3830e70430e0c39e082430e041c079c10c82790824209c0e0c39082780e0c1390830e70c38107041e420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4458 : run (boxR T) 60 1703936 655360 131072 131072 335872 344064 0x20908270824209e08421c210790824209c2090878107041e70824209c21078107041e42107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
