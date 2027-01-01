import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2512 : run (boxR T) 60 1310720 1572864 262144 524288 172032 180224 0xe0c3b013832e009c0903830e780382701ec0c38070e7030e0c00e79e041c000e0c39393907bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2513 : run (boxR T) 60 1835008 1572864 262144 524288 172032 180224 0x3b0832e038001e70401c079ec30e00c9c027bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2514 : run (boxR T) 60 262144 524288 262144 524288 180224 188416 0x701e0824c13b08241c07830ee0c382c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2515 : run (boxR T) 60 786432 262144 262144 262144 180224 188416 0xe03b082e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
