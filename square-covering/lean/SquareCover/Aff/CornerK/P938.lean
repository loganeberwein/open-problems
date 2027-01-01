import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2516 : run (boxR T) 60 1900544 1507328 65536 65536 122880 131072 0x10702409e080e4039c39041c0902780390270e708421c38324210870e0c9e0c382430e09c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2517 : run (boxR T) 60 2031616 1376256 65536 65536 122880 131072 0x10270804e432039e0804e42039c1302409e041c390c0902781070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
