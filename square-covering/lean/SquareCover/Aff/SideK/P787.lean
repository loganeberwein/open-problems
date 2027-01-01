import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2278 : run (boxR T) 60 1703936 1835008 131072 262144 98304 106496 0x21072039041c382702430e09e0c3841c30e13830e410720c39c30e130c384e030e1c04c13879030e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2279 : run (boxR T) 60 1966080 1835008 131072 262144 98304 106496 0x870840e1e084c213830e40c39c2130c384e0c39030e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2280 : run (boxR T) 60 262144 262144 262144 262144 106496 114688 0xc832701e0c13b0409c20c9078130ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
