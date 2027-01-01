import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3932 : run (boxR T) 60 589824 1507328 65536 65536 294912 303104 0x209013801e7041c107807041e4132041c139e082401e09c041e0079041c107807041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3933 : run (boxR T) 60 720896 1441792 65536 131072 294912 303104 0x3041e0c107901c0e10c380e783040e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3934 : run (boxR T) 60 917504 1310720 131072 262144 294912 303104 0x30e090830e70c38240e0c39e08240e0c39c01e03901c209078308409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
