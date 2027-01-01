import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p230 : run (boxS T true false) 60 1179648 3670016 1179648 524288 40960 49152 0x30e4c0c393b00c393030e40e09ee00c390c8327030e40e039ec00701e430e0c39c0c3907ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p231 : run (boxS T true false) 60 2949120 3670016 589824 524288 40960 49152 0x30e41c0c3907b00c393030e4ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p232 : run (boxS T true false) 60 3833856 3670016 294912 524288 40960 49152 0xc832701e410704e04c139c01c390c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
