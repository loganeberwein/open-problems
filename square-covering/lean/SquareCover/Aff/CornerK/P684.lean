import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1825 : run (boxS T true true) 60 8847360 8257536 589824 1179648 40960 49152 0x107041e03830e41c30e0c3907b0824209c107830e0c390270c3830e41ee041c1078107041ec09027041e02409c13bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1826 : run (boxS T true true) 60 5898240 5898240 1179648 1179648 49152 57344 0x20b20c38130ec30e0c3bb0320c3b030eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1827 : run (boxS T true true) 60 5308416 8257536 589824 1179648 49152 57344 0x107041e0830e4c20c393b041c1078213024ee0c38c30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
