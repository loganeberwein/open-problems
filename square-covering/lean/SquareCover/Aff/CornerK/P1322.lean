import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3544 : run (boxR T) 60 851968 917504 65536 131072 270336 278528 0x102704e02430e0c9c108790c0e10c380e78204c390270240e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3545 : run (boxR T) 60 983040 917504 65536 131072 270336 278528 0x130e0c02790804e70c807240c9e08430e09c3209041c13830e790409c107809070c830e421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
