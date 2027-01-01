import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2652 : run (boxR T) 60 1572864 524288 524288 524288 368640 376832 0x201c0827b08072e0138c107041e0bb0c380ec20902708421e0241c13b808270e0824c2090827b041c3808270321eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2653 : run (boxR T) 60 524288 1572864 524288 524288 368640 376832 0x30e0c3b0c8e0c38070ec20c3bb08c20b820c3b080380e70380e430e0c39eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
