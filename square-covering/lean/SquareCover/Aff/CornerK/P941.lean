import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2522 : run (boxR T) 60 1769472 2031616 65536 65536 122880 131072 0x2090c380701e7024320c39e0c38070e410270409e04c139c320c39009c0781304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2523 : run (boxR T) 60 1900544 1638400 65536 65536 122880 131072 0x702409e00e409c39041c09027820908270e708421c38324210870e0c9e0c83243209c21079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
