import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3633 : run (boxR T) 60 589824 983040 65536 65536 278528 282624 0x30e0c39007801e7009c1027808270824209e4209070824e0824209c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3634 : run (boxR T) 60 589824 983040 65536 65536 282624 286720 0x320c390c38301e70078041e410704e0409c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3635 : run (boxR T) 60 720896 917504 65536 131072 278528 286720 0x30e0390830e70c832421e0380e430e0c39c130e0c1390327903241c210380e78320c39070240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
