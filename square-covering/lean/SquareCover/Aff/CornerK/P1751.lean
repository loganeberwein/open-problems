import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4634 : run (boxR T) 60 2031616 393216 65536 131072 352256 360448 0x130c3830e41e03830e41c30e0c3900e790c38107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4635 : run (boxR T) 60 1703936 655360 131072 131072 352256 360448 0x30e0c1079041c38304e7041c09027820902703830e40e0c39e430409e02409c0e0c3903830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
