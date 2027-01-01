import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1184 : run (boxS T true true) 60 1179648 1179648 1179648 1179648 57344 65536 0x30e0c3830ec30e0cbb082c10704e0cb830e0c3b0c830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1185 : run (boxS T true true) 60 1179648 3538944 1179648 1179648 57344 65536 0xc3b030ee0c3b03830ec10704209e041c2090827b80e0b041c1078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
