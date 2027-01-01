import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3174 : run (boxR T) 60 1835008 786432 262144 262144 229376 237568 0x107041e084209c210827b041c1078210827084209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3175 : run (boxR T) 60 65536 1114112 65536 65536 229376 237568 0x320c39027024209e024209c3810870209e43200939c3201c90c8130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3176 : run (boxR T) 60 65536 1245184 65536 65536 229376 237568 0x20c908327041e0c383041e430e0c139c20c9083279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
