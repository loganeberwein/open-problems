import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3231 : run (boxR T) 60 1703936 393216 131072 131072 237568 245760 0x301e0c90841c0e102780387030e1e701c0782430e10270c38409e030e1c0c3879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3232 : run (boxR T) 60 1966080 131072 131072 131072 237568 245760 0x30e0c1390c832430e0c39c10c3830e7832090c380e7030e0c39e70c381304e40c832701e03209c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3233 : run (boxR T) 60 1966080 393216 131072 131072 237568 245760 0x30e03904c13830e70c3830e41070841e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
