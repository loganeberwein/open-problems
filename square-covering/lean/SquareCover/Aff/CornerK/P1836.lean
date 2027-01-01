import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4852 : run (boxR T) 60 1409024 1245184 32768 65536 368640 372736 0x1087082420c39e02421c0e0c390380e790c3830e4209c320c390780e10827082421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4853 : run (boxR T) 60 1376256 1245184 65536 65536 372736 376832 0x10704e084209c09082790241c07820903270409e70c138090702409e4070e0409c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4854 : run (boxR T) 60 1507328 1114112 65536 65536 368640 372736 0x301e0904c3830e708241c21078304e4320c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
