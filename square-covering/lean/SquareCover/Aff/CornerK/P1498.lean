import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3984 : run (boxR T) 60 589824 851968 65536 65536 303104 311296 0x30e0c3901c07807009e70c3830e410704e041c39e0c3830e41070209e041c108279c301e0c079041c381070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3985 : run (boxR T) 60 589824 983040 65536 65536 303104 311296 0x10827082430e0c39e04209c2090c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3986 : run (boxR T) 60 720896 917504 65536 131072 303104 311296 0x7041e009c1079082430e039c20c90c078301e7820908270c830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
