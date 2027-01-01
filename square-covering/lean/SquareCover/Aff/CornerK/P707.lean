import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1887 : run (boxR T) 60 1441792 393216 131072 131072 65536 73728 0x304e04c1079030e0c39c0c3830e780c3830e7030e0c39e7041c1078107041e40c3830e70430e0c39e030e1c10c879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1888 : run (boxR T) 60 1114112 589824 65536 65536 65536 69632 0x720c390c804e7040c39e030e01c079c0c3807021e790c3830e701c38083270e4041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1889 : run (boxR T) 60 1114112 589824 65536 65536 69632 73728 0x130e08324c3903270c138301e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
