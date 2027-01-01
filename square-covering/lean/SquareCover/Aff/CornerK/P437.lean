import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1179 : run (boxS T true true) 60 1179648 1179648 1179648 1179648 49152 57344 0xb0e01c07810704ec30e0c3bb08c13041e0c3b8320c3b0830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1180 : run (boxS T true true) 60 1179648 3538944 1179648 1179648 49152 57344 0xc3b030ee0c3b0c3830ec10704209e041c2090827b80e0b041c1078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1181 : run (boxS T true true) 60 2949120 1179648 589824 1179648 49152 57344 0x130e01c07b0c830ee041c1078107041ec10701e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
