import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4088 : run (boxR T) 60 2031616 1638400 65536 65536 303104 307200 0x700e09e0c087902409c320c390278090c3832708243209e70843209c2107810704e4209304e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4089 : run (boxR T) 60 2031616 1638400 65536 65536 307200 311296 0x1304e0841c2102790c383024e7080e41c20c390780e090830e70c38241e43204c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
