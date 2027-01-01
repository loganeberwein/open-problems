import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4915 : run (boxR T) 60 2031616 917504 65536 131072 376832 385024 0x102701e041c13904c13830e701c0781304e4130e0c9e0c382421c30e090879082410701e01c079c2090878101c87041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4916 : run (boxR T) 60 131072 1179648 131072 131072 376832 385024 0x30e01c079041c1078090870421e70c3830e4080e7082430e0c39e040e09c20c390c38279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
