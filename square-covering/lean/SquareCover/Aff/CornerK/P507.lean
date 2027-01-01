import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1353 : run (boxS T true true) 60 3833856 9142272 294912 294912 49152 57344 0x1070041e4041e0139c209082780e090827084e4041e039010780e7084e08072432041c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1354 : run (boxS T true true) 60 4423680 8847360 294912 589824 49152 57344 0x107041e00e4c0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1355 : run (boxS T true true) 60 1179648 5898240 1179648 1179648 57344 65536 0xe00ec0c3bb0380ec107041e041c107b80e0c3b041c1078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
