import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4520 : run (boxR T) 60 917504 262144 131072 262144 344064 352256 0xe0c3903830e70c10781070824209e43041e0c09079e0380e40e039c304e0c390827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4521 : run (boxR T) 60 589824 589824 65536 65536 344064 352256 0x30e0c390c10780704e701c1380704e430e0c39e0c07807041e410704e0409c139c1070e04c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
