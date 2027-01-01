import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4917 : run (boxR T) 60 131072 1441792 131072 131072 376832 385024 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4918 : run (boxR T) 60 393216 1179648 131072 131072 376832 385024 0x107041e0409c10279024209c10827820c390c3870832430e1e701c0781027041e410270409e0824321c2090879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4919 : run (boxR T) 60 393216 1441792 131072 131072 376832 385024 0x30e0c390c380701e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
