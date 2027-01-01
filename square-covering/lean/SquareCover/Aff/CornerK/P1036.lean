import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2771 : run (boxR T) 60 131072 1310720 131072 262144 155648 163840 0x20c390c381304e70830e430e04c10879e04c1382421c1304e090827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2772 : run (boxR T) 60 393216 1310720 131072 262144 155648 163840 0x20c079009c107820390c382708324321e7030e4070e04c139e01c824209c213820908270e430e0c39c130e0c39087b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2773 : run (boxR T) 60 262144 1835008 262144 262144 155648 163840 0x1308241e0209c2090827b0824c13807041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
