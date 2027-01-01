import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3310 : run (boxR T) 60 327680 1376256 65536 65536 245760 253952 0x10701e041c901c138041e704c38130e4320c9e04c81070e430e04c079c30e0c390c830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3311 : run (boxR T) 60 327680 1507328 65536 65536 245760 253952 0x301e0c13901c107813041e7041c078107240704e0139e0c0780e40704e0c139c13204c39007830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
