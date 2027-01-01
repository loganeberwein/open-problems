import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2793 : run (boxR T) 60 1507328 1441792 65536 131072 155648 163840 0x30e041c107903830e409c30e0c903830e7830e0c390c3830e70830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2794 : run (boxR T) 60 1179648 1835008 131072 262144 155648 163840 0xe0908704e041c390c83270c3824209e041c38324210870e0c9c210827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2795 : run (boxR T) 60 1441792 1703936 131072 131072 155648 163840 0xe01c09027903810702409e7041c09078209082708421e410702409e02409c210879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
