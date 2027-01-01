import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4694 : run (boxR T) 60 1769472 1966080 65536 131072 352256 360448 0x3041e01c21082790c38107082409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4695 : run (boxR T) 60 1900544 1703936 65536 131072 352256 360448 0x30e01c0790430e0c39c10827820c390c3830e7082430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4696 : run (boxR T) 60 2031616 1703936 65536 131072 352256 360448 0x70e01c079082420c39c2090c3830e7830e0c390c02780907041e70830e402701e021c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4697 : run (boxR T) 60 1966080 1966080 131072 131072 352256 360448 0x2090827082430e039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
