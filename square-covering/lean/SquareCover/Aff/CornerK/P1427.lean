import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3807 : run (boxR T) 60 327680 1900544 65536 65536 286720 290816 0xe090c3830e70c1078301e4103870380e430e0c39e01c0e10c380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3808 : run (boxR T) 60 327680 1900544 65536 65536 290816 294912 0x30e0390c1078301e701c10c380e7807040e1e40e10c3830e70c3830e4320c9e040e039c30e0c390c830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3809 : run (boxR T) 60 327680 2031616 65536 65536 286720 294912 0x209038270380e4301e0c39e084209c2090c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
