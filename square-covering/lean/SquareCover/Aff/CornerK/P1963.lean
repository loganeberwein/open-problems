import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5187 : run (boxR T) 60 131072 131072 131072 131072 409600 417792 0x1070e0c39041c3830e704c107830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5188 : run (boxR T) 60 65536 327680 65536 65536 409600 417792 0x320c390870830e421e08241c20939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5189 : run (boxR T) 60 65536 458752 65536 65536 409600 417792 0xe0c390830e7032420c9e0c07802704209e409070e04c139c30e0409c10790c38130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
