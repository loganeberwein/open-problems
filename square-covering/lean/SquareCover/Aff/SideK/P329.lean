import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p935 : run (boxS T true true) 60 1179648 8257536 1179648 1179648 57344 65536 0x701e04c3b01c07830ee08c23b01c07830ec0701e0c3b82308ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p936 : run (boxS T true true) 60 2949120 5898240 589824 1179648 57344 65536 0x24209e02090827b0824209c8210872e0c20908278308324201c9ec30e0c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p937 : run (boxS T true true) 60 4128768 5898240 589824 1179648 57344 65536 0x30824209c820908272e0c3807080e40e0079ec209083270e08324321c07bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
