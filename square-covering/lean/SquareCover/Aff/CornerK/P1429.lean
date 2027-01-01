import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3813 : run (boxR T) 60 589824 1441792 65536 131072 286720 294912 0x108270382407041e01079e041c20900782790382430e0c39c1304e041c10790c83278210380e701c1078041e430e04c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3814 : run (boxR T) 60 720896 1441792 65536 131072 286720 294912 0x3041e0c390c10783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3815 : run (boxR T) 60 917504 1310720 131072 262144 286720 294912 0x3201c3901c381327082430e09e0c810704e430e0c39c0e04c1390c0878301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
