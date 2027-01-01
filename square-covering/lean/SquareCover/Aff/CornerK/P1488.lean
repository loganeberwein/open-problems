import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3956 : run (boxR T) 60 2031616 1441792 65536 131072 294912 303104 0x32090704e04c390c8130e70c3830e420c39e0c824070e0c39c2090c3830e790241c10783204c139070c3830e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3957 : run (boxR T) 60 1703936 1703936 131072 131072 294912 303104 0x701e0c07908430e09c210c382781082704209e701c10878304e4210c8270384301e09e0421c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
