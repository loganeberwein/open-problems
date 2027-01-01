import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2335 : run (boxR T) 60 720896 1900544 65536 65536 110592 114688 0x204c139038703804e409c04c938101387080e409c82108270421e42024c139e4132080e41c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2336 : run (boxR T) 60 720896 2031616 65536 65536 106496 110592 0x70400784041e0079e1e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2337 : run (boxR T) 60 688128 1998848 32768 32768 110592 114688 0x21e1020390278021e7041c8090270e409320240c9c9e00870e010790824209c38087041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
