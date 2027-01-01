import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2822 : run (boxR T) 60 131072 1310720 131072 262144 163840 172032 0x102704209e0c380701e4093024e0c9c30e01c0790241c0907827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2823 : run (boxR T) 60 393216 1310720 131072 262144 163840 172032 0x209083270409e0c38090132701e4090870241e01c39c30e01c079041c107830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2824 : run (boxR T) 60 262144 1835008 262144 262144 163840 172032 0x130824209e01c2090827b0824c1078304ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
