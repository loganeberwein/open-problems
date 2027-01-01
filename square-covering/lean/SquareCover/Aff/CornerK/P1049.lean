import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2805 : run (boxR T) 60 786432 262144 262144 262144 163840 172032 0x30e090c38270c380e430e039e0c8240e09c30e0390c8327b04c83241c107820908270824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2806 : run (boxR T) 60 655360 655360 131072 131072 163840 172032 0x3210708421e0209c108279041c138304e7009c0780870e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2807 : run (boxR T) 60 655360 917504 131072 131072 163840 172032 0x30e090c209087801e70824209c3820908270824e4209070e0824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
