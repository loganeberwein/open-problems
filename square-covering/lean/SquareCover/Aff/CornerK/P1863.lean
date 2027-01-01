import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4920 : run (boxR T) 60 262144 1835008 262144 262144 376832 385024 0x30e0c3908270824209e0830e430e0c39c2090c830e7b0824209c209082782090830e7082420c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4921 : run (boxR T) 60 589824 1179648 65536 131072 376832 385024 0x107041e04209c10827902420c39c0908327820c390c38270830e430e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
