import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3376 : run (boxR T) 60 1703936 655360 131072 131072 253952 262144 0x10870421e01c39024c093830e10270c38409e7040e1c10c382780701e409070241e0c3840c39c30e10830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3377 : run (boxR T) 60 1703936 917504 131072 131072 253952 262144 0x30e0c3901c3830e70c3832430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
