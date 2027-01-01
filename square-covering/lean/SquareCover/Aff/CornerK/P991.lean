import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2652 : run (boxR T) 60 1376256 1179648 65536 131072 139264 147456 0xc38327021e01c39003930c38324e701c383240e0c3930c824e084c139e0c84321304e04c0879c009c0878070e790c827 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2653 : run (boxR T) 60 1507328 1114112 65536 65536 139264 147456 0x3210c827041e041c39 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2654 : run (boxR T) 60 1507328 1245184 65536 65536 139264 143360 0x10c3830e7030e0c9e0321c0790030e4e7021c0783241303830e4e0c3824c2139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
