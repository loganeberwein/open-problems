import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4214 : run (boxR T) 60 1900544 1900544 65536 65536 315392 319488 0x701e0c390841c2102781087040e1e701c078301e420900e70380e420c39e0430e039c0e090c383279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4215 : run (boxR T) 60 1900544 2031616 65536 65536 311296 319488 0xe090827041c3830e430e039e041c0e090879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4216 : run (boxR T) 60 2031616 1966080 65536 131072 311296 319488 0x10870421e01c0790c38241304e0c39c30e09041c1078087021e78210382708430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
