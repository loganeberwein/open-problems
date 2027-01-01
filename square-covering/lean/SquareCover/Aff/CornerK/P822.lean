import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2192 : run (boxR T) 60 589824 1441792 65536 131072 90112 98304 0x320241c1390272021c204c39078130209078038421e43200939e4130e009079c04c83209027240c9c907904c380c90270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2193 : run (boxR T) 60 720896 1441792 65536 131072 90112 98304 0x13038421e01304e41c204c1390790c09027830421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
