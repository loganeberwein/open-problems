import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2449 : run (boxR T) 60 262144 786432 262144 262144 122880 131072 0x320c904c3830e7030e0c39e0c3b030e0c39c2090c380e7810870c38130e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2450 : run (boxR T) 60 786432 262144 262144 262144 122880 131072 0x30e04c13930c381304e4e0c3b0c3830e4209c30e0c3903830e7820908270ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2451 : run (boxR T) 60 655360 786432 131072 262144 122880 131072 0x701e01c39004e70c3830e404e04c139e0c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
