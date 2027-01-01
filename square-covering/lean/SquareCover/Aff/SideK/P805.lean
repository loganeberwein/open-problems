import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2330 : run (boxR T) 60 1310720 786432 262144 262144 114688 122880 0x939070138130e41e0409304e01c39c0c3830e7b0c3830e4c30e0c39038780c383270841ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2331 : run (boxR T) 60 1835008 262144 262144 262144 114688 122880 0x320390c830e701e084c13821304e4209c30e0c3907b0c107830e0c39070c830e41ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
