import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2614 : run (boxR T) 60 524288 524288 524288 524288 311296 319488 0x32300781308241ee0c3830ec320c3bb0824209c1380ec20c3b8203b0c1382ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2615 : run (boxR T) 60 1572864 524288 524288 524288 311296 319488 0x1070840e09e0c2107b0824209c1078090704ee01c38304ec30e0421c0827bb0c830ec20b830e0b082ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
