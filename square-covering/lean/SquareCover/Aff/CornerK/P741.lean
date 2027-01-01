import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1974 : run (boxR T) 60 983040 655360 65536 131072 73728 81920 0x1c90c3830e703209e0c380e4210c80e72021c10279c1087904c138107200e41c0c9079041c81072703830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1975 : run (boxR T) 60 917504 917504 131072 131072 73728 81920 0x10870e041c1079082409c138209038270240c9e70c8413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
