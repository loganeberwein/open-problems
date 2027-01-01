import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1994 : run (boxR T) 60 327680 1441792 65536 131072 65536 73728 0x824209e02090827902090c832780824320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1995 : run (boxR T) 60 458752 1376256 65536 65536 65536 69632 0x1010078787082420c9c821082702409e420c9083272082407209c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1996 : run (boxR T) 60 458752 1376256 65536 65536 69632 73728 0xc8243209e021080e79001e1c32041c908107278080e4072039e700902724024c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
