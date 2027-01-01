import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2378 : run (boxR T) 60 786432 1310720 262144 262144 122880 131072 0x2090827082409e082420c39cb0c382e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2379 : run (boxR T) 60 655360 1835008 131072 262144 122880 131072 0x932081324030e700c39e09c01c8790132700701e41e04c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2380 : run (boxR T) 60 917504 1835008 131072 262144 122880 131072 0x201c038790827020902780c030e78704030e700c39e1e40c393030e4e009079e08421c20c907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
