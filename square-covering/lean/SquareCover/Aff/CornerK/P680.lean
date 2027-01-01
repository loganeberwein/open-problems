import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1813 : run (boxS T true true) 60 8847360 8257536 589824 1179648 32768 40960 0x107041e0c3841c30e107b08421c107830e10870c3841ee041c1078107041ec21087041e08421c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1814 : run (boxS T true true) 60 5898240 5898240 1179648 1179648 40960 49152 0x30e0130ec0c07bb0c3801c07b030eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1815 : run (boxS T true true) 60 5308416 8257536 589824 1179648 40960 49152 0x107041e0c3830e41c30e0c3907b041c107830e0c39070c3830e41ee0c38c30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
