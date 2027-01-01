import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2598 : run (boxR T) 60 1638400 1703936 65536 131072 131072 139264 0x30e009c027904c138270c38027009e41304e09e04c138241c210790c8243209c10781070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2599 : run (boxR T) 60 1769472 1638400 65536 65536 131072 135168 0x210870e0c908421c383270c84321e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2600 : run (boxR T) 60 1769472 1638400 65536 65536 135168 139264 0x3041e041c209082790c10781070824209e70824039c10781070e403900e7041e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
