import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5110 : run (boxR T) 60 917504 1703936 131072 131072 393216 401408 0x30e041c090790c383041e7041c09027820390827038304e40e0c39e4130241e02409c20c39080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5111 : run (boxR T) 60 851968 1900544 65536 65536 393216 401408 0x907080e4209e0830e42039c30e0c10790c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5112 : run (boxR T) 60 851968 2031616 65536 65536 393216 401408 0xe090270c107813041e404e039e03830e40e0c39c3080e4e041c090790c38107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
