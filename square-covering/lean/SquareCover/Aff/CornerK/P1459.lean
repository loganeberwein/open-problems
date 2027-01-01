import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3889 : run (boxR T) 60 1703936 655360 131072 131072 294912 303104 0x1087041e01c3904c21078107041e708421c30e090c3827813041e421087038240e09e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3890 : run (boxR T) 60 1703936 917504 131072 131072 294912 303104 0x3041e0c390c107830e708421c30e0390c38278107041e4210870c382430e09e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
