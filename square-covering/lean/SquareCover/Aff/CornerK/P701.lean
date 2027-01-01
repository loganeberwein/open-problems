import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1872 : run (boxR T) 60 983040 589824 65536 65536 69632 73728 0x30c38241e041c210790c10783041e70324c0782090c830e70e40841c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1873 : run (boxR T) 60 983040 720896 65536 65536 65536 73728 0x209007827080e4107201c1079e0824209c0e0900780e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1874 : run (boxR T) 60 917504 917504 131072 131072 65536 73728 0x241e041c1390c1080e7810701e7032409c8301e0390827013241e410701e0824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
