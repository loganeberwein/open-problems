import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1656 : run (boxS T true true) 60 7667712 3538944 589824 1179648 57344 65536 0x32090708241e0c107b038041e4209c1070e0c904c878209082704ee0c107807041ec09070e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1657 : run (boxS T true true) 60 8847360 2949120 589824 589824 57344 65536 0x10708241e041c107b041c10781070ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1658 : run (boxS T true true) 60 8552448 4128768 294912 589824 57344 65536 0x107200e41c20939041c81072704c38130e41e0c8132420c9c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
