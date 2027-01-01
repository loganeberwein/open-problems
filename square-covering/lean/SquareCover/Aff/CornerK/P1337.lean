import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3582 : run (boxR T) 60 65536 1900544 65536 65536 270336 274432 0x20930e082409c08279009c2090827808270824209e70824209c2093820908270824e420930e084c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3583 : run (boxR T) 60 65536 1900544 65536 65536 274432 278528 0x30e024c390c0827830824209e70209c209082780908270824209e420908270e082421c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
