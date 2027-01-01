import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1951 : run (boxR T) 60 983040 1441792 65536 131072 65536 73728 0x1072041c1087908421c078107084209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1952 : run (boxR T) 60 655360 1703936 131072 131072 65536 73728 0x202409c8108704e40932084209c9c90c078082409c90090272701e7082407041e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
