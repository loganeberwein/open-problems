import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1898 : run (boxR T) 60 1507328 720896 65536 65536 65536 73728 0x30e1084c2138107040c39e704213084e0409c0c38279e00701e0c39c01c07830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1899 : run (boxR T) 60 1441792 917504 131072 131072 65536 73728 0x3204c139041c1078107041e701304e4107041e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1900 : run (boxR T) 60 1638400 131072 65536 131072 65536 73728 0x1c0780701e700701e01c079e00701e01c079c01c0780701e7904c1078107013804e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
