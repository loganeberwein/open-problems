import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2722 : run (boxR T) 60 1245184 1245184 65536 65536 151552 155648 0x30e0903830e708430e0c39e0430e0c39c0c827907030e0c9c078070e400e4e03830e4c320939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2723 : run (boxR T) 60 1114112 1441792 65536 131072 147456 155648 0x1080701e704201c079e0c3830e421c30e0c39087904c1382421c30e0907810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
