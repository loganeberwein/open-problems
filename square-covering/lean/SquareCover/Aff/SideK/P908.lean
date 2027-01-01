import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2632 : run (boxR T) 60 1572864 524288 524288 524288 344064 352256 0x30e01cb02409c2107810704ee04c21082782c08270e024c107bb0c3832c30e03b82084209c0827b082ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2633 : run (boxR T) 60 524288 1572864 524288 524288 344064 352256 0x3201c107b0c3830ee0c38c23b0c830ec20c3b8200827b0082782090380e70c38324eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
