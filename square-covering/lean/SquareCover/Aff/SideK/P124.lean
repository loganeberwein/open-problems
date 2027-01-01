import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p375 : run (boxS T true false) 60 6782976 1572864 294912 524288 40960 49152 0x30e0c390c3830e70c3830e430e0c39e0380e40700e09e01c08279c30e0c390824c821327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p376 : run (boxS T true false) 60 7667712 1572864 589824 524288 40960 49152 0x107041e041c107b080e41c30e0c39080e7810827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p377 : run (boxS T true false) 60 8847360 1572864 589824 524288 40960 49152 0xc3900e703830e420c39e041c0c3900e7b0c830e4320c39c107820c908327041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
