import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3139 : run (boxR T) 60 393216 1835008 131072 262144 221184 229376 0x3903830e70c10783041e43041e0c39e0c3830e430e0c39c07041e0c0790421c20938107084e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3140 : run (boxR T) 60 655360 1179648 131072 131072 221184 229376 0x70e0c3904c1078107041e70c1082783041e410870824209e01c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3141 : run (boxR T) 60 655360 1441792 131072 131072 221184 229376 0x3210c078304209e703830e410827021e0209c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
