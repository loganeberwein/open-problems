import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4275 : run (boxR T) 60 131072 1179648 131072 131072 319488 327680 0x20908270824e0824209c39041c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4276 : run (boxR T) 60 65536 1441792 65536 131072 319488 327680 0x39082703830e420c9e0380e40e0c39c30e0c90790824c13820c90704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4277 : run (boxR T) 60 196608 1441792 65536 131072 319488 327680 0x107041e041c100e790409c20908278108270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
