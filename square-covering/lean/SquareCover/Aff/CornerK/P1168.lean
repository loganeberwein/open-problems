import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3127 : run (boxR T) 60 2031616 131072 65536 131072 221184 229376 0x108704209e0409c107908241c20903827820c390870830e421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3128 : run (boxR T) 60 1966080 393216 131072 131072 221184 229376 0x101c80701e7084201c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3129 : run (boxR T) 60 1835008 786432 262144 262144 221184 229376 0x701e041c107b01c078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3130 : run (boxR T) 60 65536 1114112 65536 65536 221184 229376 0x701e0c07902093804e70c380e4209302409e084c209080e79e0c3830e40e0c0c3939c2104c210380e78321303209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
