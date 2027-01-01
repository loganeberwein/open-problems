import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4644 : run (boxR T) 60 327680 1703936 65536 131072 352256 360448 0x107041e0409c10790409c10782090c830e702420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4645 : run (boxR T) 60 458752 1703936 65536 131072 352256 360448 0x107041e024209c090827902420c9c1027820c390c3830e70832430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4646 : run (boxR T) 60 393216 1966080 131072 131072 352256 360448 0x1070e041c1079041c1078107041e70c3810701e40701e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4647 : run (boxR T) 60 655360 1179648 131072 131072 352256 360448 0x1304e0c390c3830e704c13830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
