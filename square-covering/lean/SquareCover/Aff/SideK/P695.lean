import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2004 : run (boxR T) 60 655360 1441792 131072 131072 65536 73728 0x107041e013241c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2005 : run (boxR T) 60 819200 1114112 32768 65536 65536 69632 0x701e024c8210827240824209c9c390032409c90132704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2006 : run (boxR T) 60 884736 1081344 32768 32768 65536 69632 0x13082409e0c13024e020907908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
