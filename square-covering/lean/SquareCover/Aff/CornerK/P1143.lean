import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3057 : run (boxR T) 60 196608 131072 65536 131072 212992 221184 0x900e70383240e0c39e007813240e0c9c320908790241c04e0c90827821087041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3058 : run (boxR T) 60 131072 393216 131072 131072 212992 221184 0x10702409e08421c10790409c2090832780e1038072704209e708421c107830e432101c87041e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
