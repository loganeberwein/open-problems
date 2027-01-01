import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2017 : run (boxR T) 60 851968 1507328 65536 65536 65536 73728 0x7084209e010790421c20901c8278084209e7020908272402409c9e0108702409e021082790824209c1381070824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2018 : run (boxR T) 60 983040 1441792 65536 131072 65536 73728 0x1072041c1087908421c078107084209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2019 : run (boxR T) 60 655360 1703936 131072 131072 65536 73728 0x32041c80704e4132041c9c90c3808409c90090272701e702430e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
