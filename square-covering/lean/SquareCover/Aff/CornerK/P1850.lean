import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4887 : run (boxR T) 60 655360 655360 131072 131072 376832 385024 0x30e0c3903830e70c107813041e430e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4888 : run (boxR T) 60 655360 917504 131072 131072 376832 385024 0x301e04c13904c1383270c3824321e0841c139084c2107830e70c38241c30e090781304e4210701e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4889 : run (boxR T) 60 917504 655360 131072 131072 376832 385024 0x20908270841e082421c107908241c10781070e704c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
