import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1186 : run (boxS T true true) 60 3538944 1179648 1179648 1179648 57344 65536 0x1304e01c07b0c3830ee041c1078102704209ec107041e041c107bb0c830ec20cb8107041e041c107b041c07810701eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1187 : run (boxS T true true) 60 3538944 3538944 1179648 1179648 57344 65536 0x70824209e02090827b01c38e0107807041ec0bb02409c209082780e039070c83241ec04c3b81072041cb0ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
