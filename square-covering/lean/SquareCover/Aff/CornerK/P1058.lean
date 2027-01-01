import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2831 : run (boxR T) 60 983040 1245184 65536 65536 167936 172032 0x30e0c3930c8240e0c39e0c8240e0c39c10c3832790270430e0c9c08780870e4020939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2832 : run (boxR T) 60 917504 1441792 131072 131072 163840 172032 0x210830e70420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2833 : run (boxR T) 60 786432 1835008 262144 262144 163840 172032 0x2090870841e0841c107b04c13830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2834 : run (boxR T) 60 1114112 1114112 65536 65536 163840 172032 0x20c39082701c830e41321e0841c21079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
