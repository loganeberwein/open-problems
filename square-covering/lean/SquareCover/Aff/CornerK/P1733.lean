import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4586 : run (boxR T) 60 1769472 1179648 65536 131072 344064 352256 0x107080e4209e080e42039c30e0c90383279041c209080e782039080e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4587 : run (boxR T) 60 1638400 1441792 65536 131072 344064 352256 0x2090827084209e0421c10790383240e0c39c32090c3827821082708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4588 : run (boxR T) 60 1769472 1441792 65536 131072 344064 352256 0x10702409e02409c21082790241c09080e78209082708240e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
