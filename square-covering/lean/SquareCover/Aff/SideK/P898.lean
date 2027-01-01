import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2612 : run (boxR T) 60 524288 1572864 524288 524288 303104 311296 0x30e01c07b080701ee0832c130e0cbb01c1380704ec3201c210827b80209e0209c2090827b0824209c2093832130eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2613 : run (boxR T) 60 1572864 1572864 524288 524288 303104 311296 0x7b0380701ee03830ec3041e01c107bb0c80701ec0e01c07b8320c3b082ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
