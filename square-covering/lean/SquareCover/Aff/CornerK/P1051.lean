import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2810 : run (boxR T) 60 1179648 262144 131072 262144 163840 172032 0x3041e041c210790c38107041e702409c3830e4090270e0c39e03813041e40e0c1079c090270e0c902409c38327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2811 : run (boxR T) 60 1441792 262144 131072 262144 163840 172032 0x107080e42039e041c2039080e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2812 : run (boxR T) 60 1179648 655360 131072 131072 163840 172032 0x3041e0241c2108790c107810708421e702409c1078039070c381304e4e409027041e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
