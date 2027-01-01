import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3783 : run (boxR T) 60 65536 1638400 65536 65536 286720 294912 0x209082708241e0824209c2090790824c382130e704c3830e4320c9e0824209c13820908704e4130e0c39c30e0c908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3784 : run (boxR T) 60 65536 1769472 65536 65536 286720 290816 0x3009e0c082790209c2090827808270824209e708242039c20c9078209038270c84e420c9070e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
