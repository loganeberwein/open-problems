import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3981 : run (boxR T) 60 720896 589824 65536 65536 303104 307200 0x301e0c079041c1380704e704209c3810870e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3982 : run (boxR T) 60 720896 589824 65536 65536 307200 311296 0x301e0c079041c1082781070421e704209c2093810827084e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3983 : run (boxR T) 60 720896 720896 65536 65536 303104 311296 0xe0390c3830e70c13830e407041e01c1079e0380e430e0c39c30e0c3901c107807041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
