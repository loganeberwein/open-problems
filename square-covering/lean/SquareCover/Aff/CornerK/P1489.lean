import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3958 : run (boxR T) 60 1703936 1966080 131072 131072 294912 303104 0x3041e0c390c380e708421c30e013903827810701380e421e41070382421e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3959 : run (boxR T) 60 1900544 1703936 65536 131072 294912 303104 0x2090c8701e04c390840e09c210c38278108704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3960 : run (boxR T) 60 2031616 1703936 65536 131072 294912 303104 0x1070382430e0c9e009c210827900780e421082704e041c39c320c90c3827830e0c90c383270c82421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
