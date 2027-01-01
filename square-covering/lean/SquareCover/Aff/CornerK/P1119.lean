import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2998 : run (boxR T) 60 1310720 262144 262144 262144 196608 204800 0x20908270380e4209e0841c2107b04c13832421c1304e090878107084209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2999 : run (boxR T) 60 1310720 786432 262144 262144 196608 204800 0x701e024201c079c09080701e7b041c20c39082782090c380701e7082430e01c079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
