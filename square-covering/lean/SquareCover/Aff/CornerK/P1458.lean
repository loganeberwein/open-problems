import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3887 : run (boxR T) 60 2064384 196608 32768 65536 299008 303104 0x10c832701e01c0790c3830e41c30e0c390380e7830e0c3900e70c3832430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3888 : run (boxR T) 60 1966080 393216 131072 131072 294912 303104 0x701e01c39082430e0c39c10c82782090c3832704209e70c3830e410827041e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
