import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2778 : run (boxR T) 60 917504 1441792 131072 131072 155648 163840 0x3201c079040c39c030e7820c390c38270830e430e09e708070e4030e700c9e0830e430e09c0c390c3879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2779 : run (boxR T) 60 786432 1835008 262144 262144 155648 163840 0x20907041e0409c07b0c380701ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2780 : run (boxR T) 60 1114112 1114112 65536 65536 155648 163840 0x1304e0c39 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2781 : run (boxR T) 60 1114112 1245184 65536 65536 155648 159744 0xc38327021e021c39013803930c824e70c3840e0c9304e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
