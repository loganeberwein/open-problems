import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3586 : run (boxR T) 60 196608 1900544 65536 65536 270336 274432 0xe0390c0827830e7021c2090827830824209e420908270824e0824209c2090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3587 : run (boxR T) 60 196608 1900544 65536 65536 274432 278528 0x30e0c3901c20908278304209e7084209c2090827808270824209e42090270e0824209c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3588 : run (boxR T) 60 196608 2031616 65536 65536 270336 278528 0x2090380e70c380e43084209e0c08279e0824209c0e0390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
