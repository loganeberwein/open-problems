import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2581 : run (boxR T) 60 786432 1572864 262144 524288 245760 253952 0xb0380ee0c38c0701e04c2093bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2582 : run (boxR T) 60 1572864 1572864 524288 524288 245760 253952 0x230e0c3b02c0b8308ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2583 : run (boxR T) 60 262144 524288 262144 524288 253952 262144 0x130e00c9c3b0c830ee0c832c23b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2584 : run (boxR T) 60 786432 524288 262144 524288 253952 262144 0xe0027b021c108327801e0390830e70807243203824c39ee0c090278070ec093041e0c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2585 : run (boxR T) 60 1572864 524288 524288 524288 253952 262144 0x20c3b02e08072c3b02c0b8300eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
