import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2524 : run (boxR T) 60 1900544 1769472 65536 65536 122880 131072 0x300e4039e0041e4039c10790c09027803900e704e70c8421c13830e430e0c39e0c38241070e0c39c10c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2525 : run (boxR T) 60 2031616 1638400 65536 65536 122880 131072 0x10708041e4201079e08041e4201079c1070824209e08421c39041c20908278210870e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
