import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4566 : run (boxR T) 60 589824 1900544 65536 65536 344064 352256 0x320c3908270824209e0c380701e4130e0409c39c20c90830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4567 : run (boxR T) 60 589824 2031616 65536 65536 344064 352256 0xe10c3830e70c3830e4320c9e040e039c30e0390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4568 : run (boxR T) 60 720896 1966080 65536 131072 344064 352256 0x701e01c1079040e0079c30e0390c380701e78108270382407041e021c10279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
