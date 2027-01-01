import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p642 : run (boxS T true false) 60 5971968 2228224 73728 131072 0 4096 0x30e0c39320c81324c3907 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p643 : run (boxS T true false) 60 6119424 2228224 73728 131072 0 4096 0x203903830e703830e430e0c39e0c3830e430e009c090279c0704e009c090790c38132790c3830e4c830e0241c13930e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p644 : run (boxS T true false) 60 6045696 2228224 147456 131072 4096 8192 0x304e0409c0902790c38090704e70c3809324e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
