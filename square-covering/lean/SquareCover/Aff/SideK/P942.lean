import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2722 : run (boxR T) 60 1572864 524288 524288 524288 425984 434176 0xe30c107804ee0810827021ec021c087bb01c81070824209ec0209cb8024e021c087b082409c0e090380e7808700e421eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2723 : run (boxR T) 60 262144 1310720 262144 262144 425984 434176 0xe082430e039c0c8327b080e42039c3041e041c390c1078130e7803900e70c107832430e0c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
