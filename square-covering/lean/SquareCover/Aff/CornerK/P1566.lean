import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4156 : run (boxR T) 60 2031616 917504 65536 131072 311296 319488 0x2090704c107830e40e09e082409c2090c38279084209c2090382781070824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4157 : run (boxR T) 60 131072 1179648 131072 131072 311296 319488 0x209304e08241c1390c3830e70c3830e4320c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4158 : run (boxR T) 60 65536 1441792 65536 131072 311296 319488 0xe0c390c3830e70c83241e0c3813041e4320c9c13209079041c13810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
