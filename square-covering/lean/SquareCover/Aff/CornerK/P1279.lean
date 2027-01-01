import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3424 : run (boxR T) 60 1835008 1310720 262144 262144 253952 262144 0x10870421e082430e09c2090c3827b0421c10782090c38270824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3425 : run (boxR T) 60 1835008 1835008 262144 262144 253952 262144 0x30e0c39082708241e084c3b082409c0e0903830e7813041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3426 : run (boxR T) 60 262144 262144 262144 262144 262144 270336 0x30e0c90c827082421e0824209c107b041c090781070ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3427 : run (boxR T) 60 131072 655360 131072 131072 262144 270336 0x30e024c090790830e70c13809070241e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
