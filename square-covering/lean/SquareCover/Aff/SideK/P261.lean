import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p760 : run (boxS T true true) 60 2949120 3538944 589824 1179648 32768 40960 0x2108721084c830e7040c39e0830e41c20c393b040c39c1030e7820c390703830e41ee04c82cb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p761 : run (boxS T true true) 60 4128768 2949120 589824 589824 32768 40960 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p762 : run (boxS T true true) 60 3833856 4128768 294912 589824 32768 40960 0xc3908070e70209082780824209e40824209e0c20c90c38107279e041c08241e0241c2090790830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
