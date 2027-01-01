import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3611 : run (boxR T) 60 1114112 1703936 65536 131072 270336 278528 0x301e0c39013830e703804e4107084209e01c079e0c830e430e039c30e0c390c3830e790841c30e039087813080e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3612 : run (boxR T) 60 1245184 1703936 65536 131072 270336 278528 0xe0930c380e41e0824c2090790c380e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
