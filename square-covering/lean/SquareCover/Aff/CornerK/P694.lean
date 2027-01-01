import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1854 : run (boxR T) 60 131072 917504 131072 131072 65536 73728 0x84c0e13907030e4c0c393830e09070c3830e41e40e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1855 : run (boxR T) 60 327680 655360 65536 131072 65536 73728 0x209027041e0824209c07904209c0782090c832704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1856 : run (boxR T) 60 458752 655360 65536 131072 65536 73728 0x1070824209e0832401c9c0879030e0c39c209041c078301e780c381327001e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
