import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2475 : run (boxR T) 60 2031616 720896 65536 65536 126976 131072 0x20c139070c039078209070c38420c139e4039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2476 : run (boxR T) 60 1900544 851968 65536 65536 122880 131072 0x302409e00e4039c10790c09027803900e7041e708421c38324210870e0c9e041c3832430e0c9c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
