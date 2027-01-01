import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2718 : run (boxR T) 60 786432 1835008 262144 262144 147456 155648 0x2090827041e0243201c079c09080701e7b0c13810830e7040c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2719 : run (boxR T) 60 1114112 1179648 65536 131072 147456 155648 0x3210c824c13813009e70402701e01c39e00701e01c39c0c383279080138130e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2720 : run (boxR T) 60 1245184 1114112 65536 65536 147456 155648 0x132041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2721 : run (boxR T) 60 1245184 1245184 65536 65536 147456 151552 0x8701e0c900e4c0e0c393830e0c93084e70c843209304e041c0879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
