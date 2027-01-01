import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4858 : run (boxR T) 60 1376256 1376256 65536 65536 368640 372736 0x32039041c10278108270209e703830e4082702409e01c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4859 : run (boxR T) 60 1376256 1376256 65536 65536 372736 376832 0x30e0c390107830421e701c3801e41027041e084209c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4860 : run (boxR T) 60 1376256 1507328 65536 65536 368640 376832 0x70241e0409c2039080e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4861 : run (boxR T) 60 1507328 1441792 65536 131072 368640 376832 0x108270209e0209c07900e4209c0e0c390827830e0c39080e70c3830e40e0c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
