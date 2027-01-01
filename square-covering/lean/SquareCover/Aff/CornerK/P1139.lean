import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3048 : run (boxR T) 60 131072 1835008 131072 262144 204800 212992 0x30e0c3901c8327041e0c843209c0e103827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3049 : run (boxR T) 60 393216 1835008 131072 262144 204800 212992 0x30e0c0790383041e70c3830e430421e0c39e0383041e4301e0c10279c10708421e021c3904209c1078210870e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
