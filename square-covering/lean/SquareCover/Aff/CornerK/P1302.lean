import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3490 : run (boxR T) 60 65536 1900544 65536 65536 266240 270336 0x20908270209e0824209c209082790209c20908278209082708241e70824209c382090870e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3491 : run (boxR T) 60 65536 2031616 65536 65536 262144 266240 0xe0390c2090827830209e7084209c2090827808270824209e420908270824e0824209c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
