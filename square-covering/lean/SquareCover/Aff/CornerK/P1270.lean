import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3394 : run (boxR T) 60 196608 1769472 65536 65536 253952 258048 0x200790c107807041e7041c20908278107041e42090827041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3395 : run (boxR T) 60 196608 1769472 65536 65536 258048 262144 0x209009082780421e7024209c20908278108270824209e420908270e0824209c2139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3396 : run (boxR T) 60 65536 1900544 65536 65536 253952 258048 0x1070824209e041c10790824209c1078107041e7041c810724209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
