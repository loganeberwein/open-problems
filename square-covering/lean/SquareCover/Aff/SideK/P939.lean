import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2711 : run (boxR T) 60 1572864 1572864 524288 524288 417792 425984 0xb0382e0c81070ec3b0c1380ec10720c3b830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2712 : run (boxR T) 60 131072 262144 131072 262144 425984 434176 0x209087084e0824c3930421e040e09c0e09021c210c38780e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2713 : run (boxR T) 60 393216 262144 131072 262144 425984 434176 0xc078301e70c10783041e40704e0c39e0824209c213820908704e404c9c087b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2714 : run (boxR T) 60 65536 589824 65536 65536 425984 434176 0x30e0c390c870c84e0c38324c03939 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
