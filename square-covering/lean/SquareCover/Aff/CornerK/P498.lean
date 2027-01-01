import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1329 : run (boxS T true true) 60 1179648 5898240 1179648 1179648 32768 40960 0x30e030ec20c3bb01078041ec1070824209e041c09027b8041e0c13b041c09078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1330 : run (boxS T true true) 60 589824 8257536 589824 1179648 32768 40960 0x107041e0c384c30e107b041c107830e10708409ee0c10783041ec10702409e041c090827bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1331 : run (boxS T true true) 60 1769472 8257536 589824 1179648 32768 40960 0x107041e0c384c30e13b041c107830e130c384ee0c38c30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
