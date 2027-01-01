import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5132 : run (boxR T) 60 458752 655360 65536 131072 401408 409600 0x10701e01c0790c824070e0c39c1082782090870241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5133 : run (boxR T) 60 393216 917504 131072 131072 401408 409600 0x10827009e0209c39024c209027820c930824320c39e70c3830e420908270209e020c9c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
