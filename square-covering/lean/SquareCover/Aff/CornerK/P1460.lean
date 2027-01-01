import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3891 : run (boxR T) 60 1966080 786432 131072 262144 294912 303104 0x30e0c39084209c108780701e70c3830e40870e0c39e041c209078213041e430e0c39c210270421e041c0790c381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3892 : run (boxR T) 60 131072 1179648 131072 131072 294912 303104 0x2090704e08241c1390c3830e704c381304e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
