import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1980 : run (boxR T) 60 1703936 917504 131072 131072 65536 73728 0x30e0c3901c07830e70c3830e40701e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1981 : run (boxR T) 60 1966080 655360 131072 131072 65536 73728 0x30e0c3930c3830e41e0c38240c39c21030e790830e70c383241c321027810c3830e70430e0c39e430e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1982 : run (boxR T) 60 1966080 917504 131072 131072 65536 73728 0x30e0c3901c3830e70c3830e430e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1983 : run (boxR T) 60 131072 1310720 131072 262144 65536 73728 0x241c907041e041304e01c079c10c380701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
