import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3167 : run (boxR T) 60 917504 786432 131072 262144 229376 237568 0x108270842039e08240e039c30e0c390c2090380e78308240e09e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3168 : run (boxR T) 60 1179648 262144 131072 262144 229376 237568 0x2090c38270382430e039e040c39c1027830e430e0409c10279c1027009e0c0790c209082780907080e4209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
