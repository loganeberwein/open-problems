import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3466 : run (boxR T) 60 1703936 917504 131072 131072 262144 270336 0x107041e01c3908409c210278107041e7041c07830e40e10270c38409e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3467 : run (boxR T) 60 1966080 655360 131072 131072 262144 270336 0x30e04c09390830e70c13809070241e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3468 : run (boxR T) 60 1966080 917504 131072 131072 262144 270336 0x10870421e01c07908241c20907810870421e70421c10780701e42090708409e0421c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
