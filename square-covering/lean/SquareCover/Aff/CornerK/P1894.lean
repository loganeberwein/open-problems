import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5008 : run (boxR T) 60 2031616 655360 65536 131072 385024 393216 0x2090708241e0c1390c830e7024c1381304e4209e0380e4209c13041e041c2090790827904c107821308241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5009 : run (boxR T) 60 1900544 851968 65536 65536 385024 389120 0x10870824209e0c0790841c13830e708241c0938210704e420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
