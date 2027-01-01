import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2704 : run (boxR T) 60 1507328 851968 65536 65536 151552 155648 0x32090c13809303832409e7083041e42039070c38420c139e0c840e0c139c1024c21078070e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2705 : run (boxR T) 60 1507328 983040 65536 65536 147456 155648 0x9027083041e420c1079e0381070e40e041c39c3210c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
