import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3035 : run (boxR T) 60 655360 917504 131072 131072 204800 212992 0x13041e04c1082790c107830824209e70824209c090278209082708240e0c9e41070241e02409c203908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3036 : run (boxR T) 60 917504 786432 131072 262144 204800 212992 0x20390827038304e42039e08409c20390078009e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
