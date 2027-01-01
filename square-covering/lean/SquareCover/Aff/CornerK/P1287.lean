import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3448 : run (boxR T) 60 720896 851968 65536 65536 262144 266240 0x209003827830e7021c2090380e7830840e039e42090c380e70c8324209e08240e039c30e0c39083279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3449 : run (boxR T) 60 720896 851968 65536 65536 266240 270336 0x301e0901c09082783084209e70824209c209382108270824209e42090270824209e0824209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
