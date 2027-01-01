import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p172 : run (boxS T true false) 60 3833856 1572864 294912 524288 57344 65536 0x200c3870321e1c00e1c0209e0082790380e4c209382103270841e7800c8327041e0209c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p173 : run (boxS T true false) 60 4423680 1572864 294912 524288 57344 65536 0x3200c387030e1e1c030e1c0c38787b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p174 : run (boxS T true false) 60 589824 2621440 589824 524288 0 8192 0x209027024e0c3830e420c9c21390327030e41e041c107b030e41c0c39078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
