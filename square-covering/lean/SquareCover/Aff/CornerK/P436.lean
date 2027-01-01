import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1176 : run (boxS T true true) 60 4128768 1179648 589824 1179648 40960 49152 0x107041e041c107b041c1078107041ee04209c107810c3830e70430e0c39ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1177 : run (boxS T true true) 60 2949120 3538944 589824 1179648 40960 49152 0x2090c83270e0824209c13b081304ee041c3830ec20cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1178 : run (boxS T true true) 60 4128768 3538944 589824 1179648 40960 49152 0x708240e039e0c2090827b01c00e783024209ee01c2090278107041ec308241e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
