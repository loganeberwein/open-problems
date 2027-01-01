import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2915 : run (boxR T) 60 1441792 917504 131072 131072 180224 188416 0x30e009c102790409c1030e78210708241e70c138108270409e409030e70420c39e0c3832421c3209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2916 : run (boxR T) 60 1835008 262144 262144 262144 180224 188416 0x13041e084c10827b04c1078082704209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2917 : run (boxR T) 60 1703936 786432 131072 262144 180224 188416 0x20c07900c39c0278210704e70c380701e40270409e04c2139e04c382421c30e0907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
