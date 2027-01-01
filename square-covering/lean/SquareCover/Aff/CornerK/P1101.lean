import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2951 : run (boxR T) 60 720896 851968 65536 65536 188416 192512 0x10702039e020c39c10c8790c1380930138093241e70430e1c107830e40e0c9027041c824e08241c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2952 : run (boxR T) 60 720896 851968 65536 65536 192512 196608 0xe0c139080e704c1027800e70240e0c9e4304e041c200939079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2953 : run (boxR T) 60 720896 983040 65536 65536 188416 196608 0x2090c82703830e4301e0c1079e03830e40e0c39c30e0c901c07830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
