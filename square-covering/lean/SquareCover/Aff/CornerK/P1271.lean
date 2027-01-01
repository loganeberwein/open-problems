import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3397 : run (boxR T) 60 65536 1900544 65536 65536 258048 262144 0x8270824209e04209c209082790824209c093820908270824e70824c8209324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3398 : run (boxR T) 60 65536 2031616 65536 65536 253952 258048 0x200790107807041e7041c20908278107041e42090827041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3399 : run (boxR T) 60 65536 2031616 65536 65536 258048 262144 0x20900827804209e70209c20908278108270824209e420908270824e0824209c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
