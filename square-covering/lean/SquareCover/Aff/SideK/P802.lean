import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2321 : run (boxR T) 60 1769472 1966080 65536 131072 106496 114688 0x101c0787040701e1e0901304e4c204c1393810830e70420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2322 : run (boxR T) 60 1966080 1703936 131072 131072 106496 114688 0x4e0c3901c0787010724041c9c8302409e404c9032720090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2323 : run (boxR T) 60 1900544 1966080 65536 131072 106496 114688 0x41c90810727021e0c090279010704e4041c9c04c139381030e702420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
