import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3830 : run (boxR T) 60 1376256 1900544 65536 65536 286720 294912 0x308241e0c21390c380e708241c107820903827084209e4130e0c1079e04c13830e421c10870209e01c0790c3804e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3831 : run (boxR T) 60 1376256 2031616 65536 65536 286720 294912 0x30e0390421c082780701e70c830e40720c079e0824301e0c9c30e0390c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
