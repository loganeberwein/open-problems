import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4539 : run (boxR T) 60 1900544 393216 65536 131072 344064 352256 0xc3830e70321e0320c9c07908241c30e0c3902780e0c39070c3830e420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4540 : run (boxR T) 60 2031616 393216 65536 131072 344064 352256 0x30e0c39070c383240e039e0c3830e420c39c32103830e79041c107810700e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
