import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3228 : run (boxR T) 60 1441792 393216 131072 131072 237568 245760 0x701e0c390c382409c30e09027810c3870430e1e701c07830e430e090270c382409e0430e1c10c3879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3229 : run (boxR T) 60 1310720 786432 262144 262144 237568 245760 0x1087084209e0824209c2090827b0421c107820908270824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3230 : run (boxR T) 60 1703936 131072 131072 131072 237568 245760 0x30e04c09390c3830e70c38093024e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
