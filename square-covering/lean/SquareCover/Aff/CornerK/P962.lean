import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2578 : run (boxR T) 60 1179648 1703936 131072 131072 131072 139264 0x1c07904c138700701e41304e1e0841c2107904c138270070e430e1c0c390c38781304e4130e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2579 : run (boxR T) 60 1179648 1966080 131072 131072 131072 139264 0x20c3901c0781030e7040c39e70830e430e00c39c030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2580 : run (boxR T) 60 1376256 1703936 65536 131072 131072 139264 0x2009c027904c13827002701e41304e1e0824209c20907904c1381070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
