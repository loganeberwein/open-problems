import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3941 : run (boxR T) 60 1376256 1441792 65536 131072 294912 303104 0x30e0c908130e70c8240c9e0c832402701e01c39c209082790241c138130e0841c107908130e70c81304e40c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3942 : run (boxR T) 60 1507328 1376256 65536 65536 294912 303104 0x32090827032409e0830e41c304e0c139038279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
