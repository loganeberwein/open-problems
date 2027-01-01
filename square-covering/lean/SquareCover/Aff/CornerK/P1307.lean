import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3504 : run (boxR T) 60 720896 1376256 65536 65536 262144 270336 0x10704e080e409c2090279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3505 : run (boxR T) 60 720896 1507328 65536 65536 262144 270336 0xe04c390270832420c9e0832420c9c1027830e03903830e70843201c39e4304e0c203939c32009c390c38093041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3506 : run (boxR T) 60 917504 1179648 131072 131072 262144 270336 0x30e0390c380e70840e1c2090832783041e40e10870324e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
