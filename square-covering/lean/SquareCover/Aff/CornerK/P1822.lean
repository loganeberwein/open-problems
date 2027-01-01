import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4816 : run (boxR T) 60 1703936 917504 131072 131072 368640 376832 0x1304209e0c39041c10780704e70c380e4209c30e0c902781087082421e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4817 : run (boxR T) 60 1900544 589824 65536 65536 368640 376832 0x90701e0841c027901381304e701c82413041e041c079e01c807241304e04c1079c209041c07807279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4818 : run (boxR T) 60 1900544 720896 65536 65536 368640 376832 0x1082704209e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
