import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2386 : run (boxR T) 60 1900544 720896 65536 65536 114688 118784 0x30e0c39c0c3878072700721e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2387 : run (boxR T) 60 1900544 720896 65536 65536 118784 122880 0x10c380701e40e0c39c30e10c3830e780c3830e7030e0c39e700c3830e7030e0c39e030e0c39c0c3879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2388 : run (boxR T) 60 2031616 589824 65536 65536 114688 122880 0x30e02409c90c38107270841e0c0c902783024e4302409e09c0830e409c20c3939009027279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
