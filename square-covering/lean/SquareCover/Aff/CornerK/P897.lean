import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2399 : run (boxR T) 60 393216 1703936 131072 131072 114688 122880 0x30e0390701380e4209c13204c9380e090380e70c8324e4209082720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2400 : run (boxR T) 60 327680 1900544 65536 65536 114688 122880 0x10708241c09381070824e41072041c9e0c10704e0c1390c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
