import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3578 : run (boxR T) 60 196608 1638400 65536 65536 270336 274432 0x30209e0824c09082790209c209082782090827082421e70824209c3820908270e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3579 : run (boxR T) 60 196608 1638400 65536 65536 274432 278528 0x30e0c08279009c2090827808270824209e70824209c2093820908270824e420930e084c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
