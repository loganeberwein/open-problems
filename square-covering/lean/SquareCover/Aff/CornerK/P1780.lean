import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4712 : run (boxR T) 60 1441792 131072 131072 131072 360448 368640 0x209027084209e0824209c082790c138308241e70209c107810704e420930824209e0824209c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4713 : run (boxR T) 60 1441792 393216 131072 131072 360448 368640 0x304e041c0902790321c383041e70241c20c9082780e0c90827082421e4130241e08241c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4714 : run (boxR T) 60 1114112 655360 65536 131072 360448 368640 0x20907041e041c1079041c1381070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
