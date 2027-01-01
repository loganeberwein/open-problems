import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4935 : run (boxR T) 60 983040 1900544 65536 65536 380928 385024 0x1070824209e0824209c1087902409c209082782090832708421e708421c10781070e42108704e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4936 : run (boxR T) 60 983040 2031616 65536 65536 376832 385024 0x10702409e041c1079041c20908278210827041e7041c3830e421087041e0c39e0c383241070e0c9c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
