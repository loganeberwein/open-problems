import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p73 : run (boxS T true false) 60 1179648 524288 1179648 524288 40960 49152 0x1030e7040c39e3040c39c1030e78e040c39c1030e78c1030e7040c39e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p74 : run (boxS T true false) 60 2949120 524288 589824 524288 40960 49152 0x320c9320824c9030e7008278021e40c3830e4c320c939e30209c380870e40c39c1030e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p75 : run (boxS T true false) 60 3833856 262144 294912 262144 40960 49152 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p76 : run (boxS T true false) 60 3686400 655360 147456 131072 40960 49152 0x324c38320c9304e4c139 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
