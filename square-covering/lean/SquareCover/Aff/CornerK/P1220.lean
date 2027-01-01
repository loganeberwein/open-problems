import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3265 : run (boxR T) 60 458752 131072 65536 131072 245760 253952 0x32041c3908130e702409e03824209c30e0c10790c80e790830e420c9c090278210870c80e432039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3266 : run (boxR T) 60 327680 393216 65536 131072 245760 253952 0x907024e08243201c39c103279041c3820c90832702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3267 : run (boxR T) 60 458752 327680 65536 65536 245760 253952 0x32041c390c81070e702409e0380e40e09c30e0c10790c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
