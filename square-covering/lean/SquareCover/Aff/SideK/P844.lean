import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2437 : run (boxR T) 60 1507328 1179648 65536 131072 139264 147456 0xe0c93084e0c07930c38324e021c841c038327930039c0c8780c8724e030e0c9c383240139c10c3830e79027 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2438 : run (boxR T) 60 1441792 1441792 131072 131072 139264 147456 0x2090704e0824209c10790408721c38130e70c8324209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2439 : run (boxR T) 60 1179648 1835008 131072 262144 139264 147456 0x320070e40701e0c9c20901c3827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2440 : run (boxR T) 60 1376256 1703936 65536 131072 139264 147456 0x200c9c02790421c07830e0907084e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
