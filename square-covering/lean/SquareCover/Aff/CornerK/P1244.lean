import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3323 : run (boxR T) 60 589824 1114112 65536 65536 245760 253952 0x10827010878041e41087082421e041c20939e041c041e0079041c1380704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3324 : run (boxR T) 60 589824 1245184 65536 65536 245760 253952 0x20390870c0938304e430e039e0c380e41c30e0c390380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3325 : run (boxR T) 60 720896 1179648 65536 131072 245760 253952 0x304e009390c07830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3326 : run (boxR T) 60 589824 1376256 65536 65536 245760 249856 0x13041e0c390c3832701c0780701e40824e0139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
