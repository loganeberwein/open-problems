import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3415 : run (boxR T) 60 917504 1179648 131072 131072 253952 262144 0x10870380e40e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3416 : run (boxR T) 60 917504 1441792 131072 131072 253952 262144 0x300e4e024c0e0939038270c13830e41c107084209e041c0790804e7830e0c3903830e70c07830e430e0c39e4304e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3417 : run (boxR T) 60 655360 1703936 131072 131072 253952 262144 0x1070421e0c39084209c210c80e78107041e70c3810870e410270209e08421c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
