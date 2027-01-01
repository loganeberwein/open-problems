import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2292 : run (boxR T) 60 1703936 1966080 131072 131072 98304 106496 0x210870e0c10721041c87908421c383041c8410721e708107240701e041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2293 : run (boxR T) 60 1966080 1835008 131072 262144 98304 106496 0x210c38270c380e430e039e084c213804c138701304e1e4204c139c2130841e01304e1c04c38790c381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
