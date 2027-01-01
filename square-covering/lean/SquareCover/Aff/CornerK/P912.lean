import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2442 : run (boxR T) 60 2031616 1638400 65536 65536 114688 122880 0x107084e0824209c39041c3821087270c38324209e0c0902780e430241e039c3202409c90809027279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2443 : run (boxR T) 60 2031616 1769472 65536 65536 114688 122880 0x30e08421c901c03878210870e70c8430e1e0c0902780e4302409e039c202409c90809027279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
