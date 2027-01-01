import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1173 : run (boxS T true true) 60 1179648 1179648 1179648 1179648 40960 49152 0x20c3b02e01c38107041ec3204c3bb08c13041e0c13b80c3b0830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1174 : run (boxS T true true) 60 1179648 3538944 1179648 1179648 40960 49152 0x30e04c3b0c3830ee0c3b0c3830ec10704209e041c2090827b820b041c1078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1175 : run (boxS T true true) 60 2949120 1179648 589824 1179648 40960 49152 0x10701e041c107b0c381070ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
