import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4620 : run (boxR T) 60 1179648 655360 131072 131072 352256 360448 0x209087041e041c1079041c107810704e7041c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4621 : run (boxR T) 60 1179648 917504 131072 131072 352256 360448 0x32090c82708421e08421c10790c824209c2108782107041e7041c10781070e410701e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
