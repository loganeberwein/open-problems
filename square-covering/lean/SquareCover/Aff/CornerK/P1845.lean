import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4876 : run (boxR T) 60 1703936 1441792 131072 131072 368640 376832 0x20c3901c3810270409e70c107810704209e407041e041c03908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4877 : run (boxR T) 60 1900544 1179648 65536 131072 368640 376832 0x2090c3830e702420c39e0c3830e430e09c30e0c390c82790c382421c30e09087821070841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
