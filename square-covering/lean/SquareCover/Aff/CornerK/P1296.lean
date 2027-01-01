import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3474 : run (boxR T) 60 458752 1245184 65536 65536 262144 266240 0x41e007904209c2090827808270824209e70824209c13820908270824e420930e0824c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3475 : run (boxR T) 60 458752 1245184 65536 65536 266240 270336 0x7041e01c107904209c08278108270824209e7041c108278090704209e4108270e0421c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3476 : run (boxR T) 60 327680 1376256 65536 65536 262144 266240 0x209082704209e0824209c209390421c3820930e70c82420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
