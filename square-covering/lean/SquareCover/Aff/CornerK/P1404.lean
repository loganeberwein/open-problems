import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3751 : run (boxR T) 60 1179648 655360 131072 131072 286720 294912 0x90270e0c80e432039c09027902409c38320390c80e702409e70c3830e4301e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3752 : run (boxR T) 60 1179648 917504 131072 131072 286720 294912 0x9070e0c80e43209c1079041c38320390c80e702409e70832420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
