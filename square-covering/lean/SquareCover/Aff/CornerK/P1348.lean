import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3609 : run (boxR T) 60 1179648 1310720 131072 262144 270336 278528 0xe0390c38270c107830e43041e0c39e0c0780e4301e09c1070421e0c3908421c30e090c38278301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3610 : run (boxR T) 60 1441792 1310720 131072 262144 270336 278528 0x2090c827084209e0c3830e410701e0c39c30e090c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
