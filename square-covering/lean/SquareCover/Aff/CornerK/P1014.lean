import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2711 : run (boxR T) 60 393216 1310720 131072 262144 147456 155648 0x270420c9e030e4c20c39082790824209c20938210870824e701c0780c9304e430e09e0824209c821087243204c9c2107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2712 : run (boxR T) 60 262144 1835008 262144 262144 147456 155648 0x130824209e040e0c0279c20c90c81070e7b0824c13810830e704201c079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
