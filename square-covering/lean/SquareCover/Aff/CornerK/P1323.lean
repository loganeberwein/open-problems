import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3546 : run (boxR T) 60 1179648 131072 131072 131072 270336 278528 0x70421e0c079084209c20908278087084209e704209c20908781070824209e420908270824209e084209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3547 : run (boxR T) 60 1179648 393216 131072 131072 270336 278528 0x30e090380e70c107830e40704209e0c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3548 : run (boxR T) 60 1441792 262144 131072 262144 270336 278528 0x20908270824209e0c3830e4070e0c39c30e090c1087830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
