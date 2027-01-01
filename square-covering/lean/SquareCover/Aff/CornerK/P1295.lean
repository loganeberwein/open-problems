import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3471 : run (boxR T) 60 327680 1179648 65536 131072 262144 270336 0x320c90827082421e0824209c2090790824209c10782090327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3472 : run (boxR T) 60 458752 1114112 65536 65536 262144 266240 0x20908270824e0824320c39c209390c83241c1078320c93041e708243204c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3473 : run (boxR T) 60 458752 1114112 65536 65536 266240 270336 0x908270824209e0824209c209390824209c3820c908701e70c8324209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
