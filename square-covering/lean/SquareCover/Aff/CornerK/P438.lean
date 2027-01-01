import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1182 : run (boxS T true true) 60 4128768 1179648 589824 1179648 49152 57344 0x107041e041c107b01c138107041ee04209c10781080e70420c39ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1183 : run (boxS T true true) 60 3538944 3538944 1179648 1179648 49152 57344 0x708242039e02090827b01c078e0c2090783041ec01e0c107bb0824209c21380e039082704ec04c13b81072041cb02ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
