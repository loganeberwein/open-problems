import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2309 : run (boxR T) 60 1900544 196608 65536 65536 110592 114688 0x20c90c830e7009e0c832430e0c139c0c830e7903270c380270e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2310 : run (boxR T) 60 2031616 65536 65536 65536 106496 114688 0x304e0c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2311 : run (boxR T) 60 2031616 196608 65536 65536 106496 110592 0x20930824e084c20939070c380e4c30e0c3900e7820930c38240e039e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2312 : run (boxR T) 60 2031616 196608 65536 65536 110592 114688 0x30e0c3930c3830e4e03824c30e0c3939070c3830e4c30e0c3907830e0c3930c3830e41e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
