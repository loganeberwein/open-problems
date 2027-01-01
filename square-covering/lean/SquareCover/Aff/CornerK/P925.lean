import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2477 : run (boxR T) 60 1900544 983040 65536 65536 122880 131072 0x302409e00e4039c10790c09027803900e7041e708421c38324210870e0c9e0c383241070e0c9c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2478 : run (boxR T) 60 2031616 851968 65536 65536 122880 131072 0x10c3870804e42039e08041e4201079c1070824209e08421c39041c20908278210870e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
