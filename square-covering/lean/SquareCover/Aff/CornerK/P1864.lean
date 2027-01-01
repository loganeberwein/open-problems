import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4922 : run (boxR T) 60 720896 1179648 65536 131072 376832 385024 0x107041e04209c108279082420c39c2090830e78201c390c3830e70830e430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4923 : run (boxR T) 60 655360 1441792 131072 131072 376832 385024 0x30e0c390c380701e70c3830e430e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4924 : run (boxR T) 60 851968 1179648 65536 131072 376832 385024 0x107041e032430e0c39c10832790c830e410701e0c39c20c90c3830e7830e0390c38270c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
