import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2240 : run (boxR T) 60 1310720 786432 262144 262144 98304 106496 0x701e01c39004e70c3830e4204c139e041c0907b01c804e4130e04c39c0c3830e780902704ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2241 : run (boxR T) 60 1835008 262144 262144 262144 98304 106496 0x1301304e4e0c3830e4c30e0c393b041c381304e410721c30e04c13907810c870e01c0c879041c8708070e41ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
