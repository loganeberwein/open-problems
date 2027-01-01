import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2696 : run (boxR T) 60 262144 1835008 262144 262144 409600 417792 0x390830e70c843209e03830e40e0c079c1070e09041c38327b0c81070ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2697 : run (boxR T) 60 786432 1572864 262144 524288 409600 417792 0x20cb0383041ee0c1380ec07041e041c2107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2698 : run (boxR T) 60 1572864 1572864 524288 524288 409600 417792 0xb038e0810701ec0cbb0380ec304e0c3b83038ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
