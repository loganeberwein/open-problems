import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2350 : run (boxR T) 60 1638400 1179648 65536 131072 106496 114688 0x100701e01c39c0c3830e780c383270321e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2351 : run (boxR T) 60 1769472 1179648 65536 131072 106496 114688 0xc901c3840c3930c3824e0c84c139c04c1380327021e78040c39c0c82780c8701e70070e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2352 : run (boxR T) 60 1703936 1441792 131072 131072 106496 114688 0x201c908327041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
