import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3418 : run (boxR T) 60 655360 1966080 131072 131072 253952 262144 0x107041e0c1079041c107830e70c810704e430e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3419 : run (boxR T) 60 917504 1703936 131072 131072 253952 262144 0x30e090c38240e039c3210c3830e7810827030e09e70c07830e410c07830e7040721e0209c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3420 : run (boxR T) 60 917504 1966080 131072 131072 253952 262144 0x30e0c390c380e70c107830e4304e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
