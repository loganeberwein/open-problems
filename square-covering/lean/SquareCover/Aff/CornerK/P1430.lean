import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3816 : run (boxR T) 60 655360 1835008 131072 262144 286720 294912 0x10704e041c10790c381070e70c38130e4301e0c079e0c3830e430e039c10704209e01c1079041c209082781070824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3817 : run (boxR T) 60 917504 1835008 131072 262144 286720 294912 0x30e0c39007830e70c1078301e4107041e01c1079e0c1078301e4304e04c139c1070e041c1079081327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
