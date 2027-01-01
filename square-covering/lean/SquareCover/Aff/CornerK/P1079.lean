import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2891 : run (boxR T) 60 1835008 1310720 262144 262144 172032 180224 0x10700e41e082430e0409c0279c30e10c3800e700c9e7b0813241c0e0c3907810c38027009e7084301e009c08279ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2892 : run (boxR T) 60 1835008 1835008 262144 262144 172032 180224 0x7041e041c10827b0421c2102782090c8327041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2893 : run (boxR T) 60 262144 262144 262144 262144 180224 188416 0xe0908270c3824209e08243209c107b0c380e4209c30e0908781304ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
