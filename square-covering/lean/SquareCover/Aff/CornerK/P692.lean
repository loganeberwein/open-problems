import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1850 : run (boxR T) 60 131072 393216 131072 131072 65536 73728 0x20c3930c38324e0c3830e41c320907907084c0e039082781070078041e40e0139e4041e0209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1851 : run (boxR T) 60 393216 131072 131072 131072 65536 73728 0x10830e70420c9e030e0c39c090c383279041c1380390270c830e409e70209c0780c8701e404e08324c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
