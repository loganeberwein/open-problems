import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p763 : run (boxS T true true) 60 4423680 4128768 294912 589824 32768 40960 0xc39080701e7020908278308242039e40824209e01c0e00790c38107041e79e041c08241e02090790827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p764 : run (boxS T true true) 60 1179648 1179648 1179648 1179648 40960 49152 0xc3b038e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p765 : run (boxS T true true) 60 589824 3538944 589824 1179648 40960 49152 0x107041e041c107b041c10082780209e781070209082780824209e408241e0209079ee038c308241e0bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
