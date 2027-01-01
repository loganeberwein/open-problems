import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4321 : run (boxR T) 60 2031616 1703936 65536 131072 319488 327680 0x32090827082409e0241c090790c830e430e09c2090c3830e7830e09038270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4322 : run (boxR T) 60 1900544 1900544 65536 65536 319488 327680 0x20c390270830e42039e024c093810270409e430e04c139c093024e0409c102790c3813080e41e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
