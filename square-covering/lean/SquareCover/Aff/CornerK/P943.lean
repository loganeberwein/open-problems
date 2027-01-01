import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2526 : run (boxR T) 60 2031616 1769472 65536 65536 122880 131072 0x20907080e42039e080e42039c302409e08421c390c20902780e1087041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2527 : run (boxR T) 60 1900544 1900544 65536 65536 122880 131072 0x102702409e00e4039c09079084c209027803900e70e7084209c10278093024e4210870e0c9e0c38243209c30e09079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
