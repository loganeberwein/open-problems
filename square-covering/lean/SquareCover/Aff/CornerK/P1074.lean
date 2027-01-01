import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2876 : run (boxR T) 60 720896 1179648 65536 131072 172032 180224 0x321084c38301e70070e0c39e030e0c39c0c82790c3802700e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2877 : run (boxR T) 60 655360 1441792 131072 131072 172032 180224 0x21087041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2878 : run (boxR T) 60 851968 1114112 65536 65536 172032 180224 0x1070e040c39c10279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2879 : run (boxR T) 60 851968 1245184 65536 65536 172032 176128 0x10c3832701e021c3900824e70c38324209304e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2880 : run (boxR T) 60 851968 1245184 65536 65536 176128 180224 0x30e0c9308430e0c39e0840e0c39c0c832790703209c078070e4024e02139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
