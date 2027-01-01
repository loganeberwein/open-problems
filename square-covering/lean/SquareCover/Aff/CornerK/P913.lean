import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2444 : run (boxR T) 60 1900544 1966080 65536 131072 114688 122880 0x1304e0c3824c30e093908704c3830e0930c3824e421e009c0278242024c0939c027009e0908093024e79041c13810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2445 : run (boxR T) 60 2031616 1900544 65536 65536 114688 122880 0x130e08421c90c38210872708421e0c0902780e4302409e039c202409c90809027279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
