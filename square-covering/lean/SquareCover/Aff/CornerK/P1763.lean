import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4666 : run (boxR T) 60 1114112 1376256 65536 65536 352256 360448 0x210827082421e01c2107904c3830e70824c138130e43209e0382430e0c9c130e0c390c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4667 : run (boxR T) 60 1114112 1507328 65536 65536 352256 356352 0x304e0c390c382704c107830e40870841e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4668 : run (boxR T) 60 1114112 1507328 65536 65536 356352 360448 0x301e01c079041c1038781304e701c08278070421e420390c38270824209e04209c320908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
