import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3600 : run (boxR T) 60 983040 1179648 65536 131072 270336 278528 0x210c80e702420c9e041c210c3827901c38041e43209c0c90278107041c380e41321e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3601 : run (boxR T) 60 917504 1441792 131072 131072 270336 278528 0x2039070241e041c320390879041c107813041e704c0907820c902708241e4304e0409c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
