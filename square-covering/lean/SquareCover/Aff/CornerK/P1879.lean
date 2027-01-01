import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4964 : run (boxR T) 60 1900544 1179648 65536 131072 376832 385024 0x701e0409c1027902420c39c090830e78320c390c3830e70830e430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4965 : run (boxR T) 60 2031616 1179648 65536 131072 376832 385024 0x701e04209c108279082430e01c39c2090c3830e7830e01c079041c1078130e70c3830e4070e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4966 : run (boxR T) 60 1966080 1441792 131072 131072 376832 385024 0x2090c3830e7024320c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
