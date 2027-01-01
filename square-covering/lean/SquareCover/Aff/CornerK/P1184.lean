import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3169 : run (boxR T) 60 1441792 262144 131072 262144 229376 237568 0x2090c3827082430e09e04039c1030e7830e40704e0409c10279c1030e7040c39e0c3904c13810270409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3170 : run (boxR T) 60 1310720 786432 262144 262144 229376 237568 0x10270421e024209c2090827b041c107810827084209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
