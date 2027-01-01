import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1042 : run (boxS T true false) 60 8404992 3932160 147456 262144 8192 16384 0xc3830e7030e0c39e01304e04c139c0c381304e790c830e4320c39c2090827830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1043 : run (boxS T true false) 60 8699904 3801088 147456 131072 8192 16384 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
