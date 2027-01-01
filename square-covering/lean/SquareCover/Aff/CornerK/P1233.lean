import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3297 : run (boxR T) 60 1703936 393216 131072 131072 245760 253952 0xc39070830e41e0420c39c10830e790c381304e70830e41c20c3907810830e70840e0c39e430e024c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3298 : run (boxR T) 60 1966080 131072 131072 131072 245760 253952 0x701e01c39082410701e041c079c101c807278104c078301e704070e0c39e70c3832410827041e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
