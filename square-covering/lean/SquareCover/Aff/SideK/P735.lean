import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2124 : run (boxR T) 60 1179648 262144 131072 262144 81920 90112 0x2090c3830e7082430e0c39e082430e0c139c0901c078107009e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2125 : run (boxR T) 60 1441792 262144 131072 262144 81920 90112 0x7041e0904c138304e70090272430e02409c39e00e1c380724130c8130e4e04c30e0c3939c041c904c38320c390704e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
