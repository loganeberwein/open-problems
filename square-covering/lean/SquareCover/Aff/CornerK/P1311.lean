import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3516 : run (boxR T) 60 1310720 1310720 262144 262144 262144 270336 0x1087041e082430e0c9c2090827b082421c0e0903827820908270384209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3517 : run (boxR T) 60 1179648 1703936 131072 131072 262144 270336 0x930824209e04c21027903827038242039c30e090c3830e7821082700e09e430380e4e0c0e03939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3518 : run (boxR T) 60 1179648 1966080 131072 131072 262144 270336 0x30e0390421c08278070e70c107830e4087041e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
