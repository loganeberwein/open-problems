import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4677 : run (boxR T) 60 1114112 1703936 65536 131072 352256 360448 0x701e041c108279082420c39c20903830e782090c3830e7082430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4678 : run (boxR T) 60 1245184 1703936 65536 131072 352256 360448 0x10701e01c107904209c108278090830e7082430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4679 : run (boxR T) 60 1179648 1966080 131072 131072 352256 360448 0x1070e0c39041c3830e70c82430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4680 : run (boxR T) 60 1376256 1703936 65536 131072 352256 360448 0x3209087041e041c39084209c1027810827042039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
