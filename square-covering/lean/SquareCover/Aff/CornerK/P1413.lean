import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3773 : run (boxR T) 60 196608 1507328 65536 65536 286720 290816 0x30824209e009c209082790824209c2093820908270824e708241c3820930e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3774 : run (boxR T) 60 196608 1507328 65536 65536 290816 294912 0x30209e0c09082790209c209082782090827082421e70824209c2138209082704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
