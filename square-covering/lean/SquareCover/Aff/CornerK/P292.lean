import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p799 : run (boxS T true false) 60 5603328 2883584 294912 262144 16384 24576 0x301e0c0279041c1078102702409e7041c10780908270824209e4107041e024209c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p800 : run (boxS T true false) 60 6193152 2621440 294912 524288 16384 24576 0x30e0c390c3830e70c3830e430e0c079e0c38301e4301e01c10279c0704e041c09027901c107809027024209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
