import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3498 : run (boxR T) 60 393216 1966080 131072 131072 262144 270336 0x301e039041c107807041e701c107807041e410704209e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3499 : run (boxR T) 60 589824 1114112 65536 65536 262144 266240 0x30e0c390380e70c108278300e039e420908270c830e420c9e0209c30e0390c83279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
