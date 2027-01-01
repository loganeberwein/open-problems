import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1937 : run (boxR T) 60 720896 1179648 65536 131072 65536 73728 0x104c1380727041304e1e041c1079030e41c0c1390780701e0c901304e701c078404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1938 : run (boxR T) 60 655360 1441792 131072 131072 65536 73728 0x107041e013241c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1939 : run (boxR T) 60 819200 1114112 32768 65536 65536 69632 0x301e024c821087240824209c9c9002409c902704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
