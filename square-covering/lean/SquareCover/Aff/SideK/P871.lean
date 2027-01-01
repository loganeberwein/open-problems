import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2527 : run (boxR T) 60 655360 786432 131072 262144 188416 196608 0xc87209080e4c0e0c39080e7830e0c07903830e70c843209e70430e10c870e01c39e0241c0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2528 : run (boxR T) 60 917504 786432 131072 262144 188416 196608 0x304e04c07900e701c08278082724304e04c203939e024c093b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
