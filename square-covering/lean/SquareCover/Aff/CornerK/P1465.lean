import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3902 : run (boxR T) 60 65536 1638400 65536 65536 294912 299008 0x8270824209e024209c209082790824209c138209070e7084c38130e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3903 : run (boxR T) 60 65536 1638400 65536 65536 299008 303104 0x30824209e009c209082790824209c20907820908270824e7082421c138209070e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
