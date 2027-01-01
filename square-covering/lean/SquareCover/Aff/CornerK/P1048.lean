import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2802 : run (boxR T) 60 262144 262144 262144 262144 163840 172032 0x210870824209e0824209c209027b08241c2090781304ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2803 : run (boxR T) 60 131072 786432 131072 262144 163840 172032 0x30e0c390c38270c3830e43209e0c3830e430e0c39c30e0c90c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2804 : run (boxR T) 60 393216 786432 131072 262144 163840 172032 0x20390c382704c138130e430e09e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
