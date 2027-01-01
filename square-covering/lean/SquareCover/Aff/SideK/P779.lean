import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2251 : run (boxR T) 60 1900544 983040 65536 65536 98304 102400 0x13041e01c087903830e7084039c2103830e780870421e4304e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2252 : run (boxR T) 60 1900544 983040 65536 65536 102400 106496 0x13024e024c0e03939080e703830e41c302409e04c13907830e0c39070c3830e42039e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2253 : run (boxR T) 60 2031616 917504 65536 131072 98304 106496 0xe0c39070c38304e41e0c13830e41c1304e0c079082790c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
