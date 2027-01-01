import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2355 : run (boxR T) 60 2031616 1114112 65536 65536 114688 122880 0x24c903270e03824c04c9032782039070c107830e41e4304e0c39c304e0c8213041e4039c139009070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2356 : run (boxR T) 60 2031616 1245184 65536 65536 114688 118784 0x70409e0c390c02782430241e0c39c01c90c81070e7810c38270430421e09e7010272430e024320c39c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
