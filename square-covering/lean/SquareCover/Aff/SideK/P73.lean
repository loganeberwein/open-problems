import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p213 : run (boxS T true false) 60 1179648 3670016 1179648 524288 32768 40960 0xc3824c30e13b030e1070c384209ee030e0c213908270c3820930e40e09ec0c38303824e4320c9c30e0c8324c393ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p214 : run (boxS T true false) 60 2949120 3670016 589824 524288 32768 40960 0xc3830e41c30e0c393b030e0930c3824ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p215 : run (boxS T true false) 60 3833856 3670016 294912 524288 32768 40960 0x21c07830e0c907041e4130e04c39c30e04c39087b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p216 : run (boxS T true false) 60 4276224 3276800 147456 131072 32768 40960 0x320c907041e0c8241c139 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
