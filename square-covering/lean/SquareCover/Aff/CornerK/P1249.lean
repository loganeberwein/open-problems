import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3338 : run (boxR T) 60 131072 655360 131072 131072 253952 262144 0x701e0c3904c138210708409e70421c108780701e4130241e038409c30e10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3339 : run (boxR T) 60 131072 917504 131072 131072 253952 262144 0x10704e04c390c3830e70c383024e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3340 : run (boxR T) 60 393216 655360 131072 131072 253952 262144 0x107041e041c13904c3821032701e701c07830e4304e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
