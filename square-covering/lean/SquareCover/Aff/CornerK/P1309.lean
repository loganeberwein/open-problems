import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3510 : run (boxR T) 60 655360 1966080 131072 131072 262144 270336 0x32041c390c3810270e70824301e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3511 : run (boxR T) 60 851968 1638400 65536 65536 262144 266240 0x721041c210278107041e70382420903827030e039e0209c0879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3512 : run (boxR T) 60 851968 1638400 65536 65536 266240 270336 0xe090270824320c39e08421c0827903824c209082780908703824209e7009c3810c8724090270e0c830e432039c0903279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
