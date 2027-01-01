import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3656 : run (boxR T) 60 1835008 786432 262144 262144 278528 286720 0x204c139082708130e4209e0c3824107041e01c39c2090c3827b0830e4209c20c390827820908270824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3657 : run (boxR T) 60 65536 1179648 65536 131072 278528 286720 0x30e0c390830e70c3830e430e0c39e0382430e0c39c30e0c390c3830e7904c0907830e0c3900e70c3830e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
