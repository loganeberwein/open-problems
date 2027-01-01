import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3477 : run (boxR T) 60 327680 1376256 65536 65536 266240 270336 0x2090270824209e0824209c2090827904209c38108270e7084c8324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3478 : run (boxR T) 60 327680 1507328 65536 65536 262144 266240 0x209e0390209c209082780870824209e70824209c2090827820908270824209e420908270e082421c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3479 : run (boxR T) 60 294912 1507328 32768 65536 266240 270336 0x2090270824209e0824209c209082790824209c2093820908270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
