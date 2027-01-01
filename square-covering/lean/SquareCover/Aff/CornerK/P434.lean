import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1171 : run (boxS T true true) 60 2949120 3538944 589824 1179648 32768 40960 0x210c870e0c13b0c381304ee041c078107041ec30e01c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1172 : run (boxS T true true) 60 4128768 3538944 589824 1179648 32768 40960 0x7080e401e0079e041c2090827b041c2039007801e781070830e4209ee041c20908278107041ec1070824209e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
