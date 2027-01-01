import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p136 : run (boxS T true false) 60 1179648 524288 1179648 524288 40960 49152 0x1030e7040c39e3040c39c1030e78e040c39c1030e78c21030e70c3830e40c139e3a (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p137 : run (boxS T true false) 60 2949120 524288 589824 524288 40960 49152 0x209320824c9030e700827801e40c38324c320939e30209c3830e40c39c1030e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p138 : run (boxS T true false) 60 3833856 262144 294912 262144 40960 49152 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
