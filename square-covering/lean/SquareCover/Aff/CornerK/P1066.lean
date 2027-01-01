import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2851 : run (boxR T) 60 655360 262144 131072 262144 172032 180224 0x2093204c90c827084209e082430e09c2090c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2852 : run (boxR T) 60 917504 131072 131072 131072 172032 180224 0x3038401e1e08421c390c041e1013878210870e7041c38324130e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2853 : run (boxR T) 60 917504 393216 131072 131072 172032 180224 0x10708421e08421c39041c210878210870e7041c107830e4107041e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
