import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3463 : run (boxR T) 60 2031616 131072 65536 131072 262144 270336 0x10827041e041c10790c383242108270209e0209c08279c209021c3830e782090209c087808270e7082430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3464 : run (boxR T) 60 1966080 393216 131072 131072 262144 270336 0x320901c3830e7082430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3465 : run (boxR T) 60 1703936 655360 131072 131072 262144 270336 0x1304e0830e41c20c390790830e704c13820c39070830e41e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
