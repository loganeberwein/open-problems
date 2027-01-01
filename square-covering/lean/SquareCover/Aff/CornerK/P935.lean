import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2507 : run (boxR T) 60 1900544 1114112 65536 65536 122880 131072 0x302409e02409c0790c09027803900e7041e708421c38324210870e0c9e0c382430e0c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2508 : run (boxR T) 60 1867776 1245184 32768 65536 122880 126976 0x87210c3830e4c30e0c93830e0c9030e708430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2509 : run (boxR T) 60 1933312 1245184 32768 65536 122880 126976 0x1c3830e7030e0c9e0321c901304e4c1304e0c3938130e01c079301c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
