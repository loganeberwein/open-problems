import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2414 : run (boxR T) 60 1376256 1703936 65536 131072 131072 139264 0x200c39c0279024c3813270070e430e09e03841c213830841e41070e0c39c1320c90827908241c138209082704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2415 : run (boxR T) 60 1507328 1703936 65536 131072 131072 139264 0x790c138270802700c39e4090703241e0c1079e041c04e0903827908421c30e0390c82781308421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
