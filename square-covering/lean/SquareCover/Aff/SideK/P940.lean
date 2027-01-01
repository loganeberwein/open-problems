import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2715 : run (boxR T) 60 65536 720896 65536 65536 425984 434176 0xe0c390380e70c0783009e43038241e04c20939e0c380e430e0c139c070e0c3904c2138130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2716 : run (boxR T) 60 196608 655360 65536 131072 425984 434176 0x2009390209c209080e78082708240e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2717 : run (boxR T) 60 131072 917504 131072 131072 425984 434176 0x7201c39084c2090382780708241e70c383240c3830e70e0320c9c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2718 : run (boxR T) 60 393216 786432 131072 262144 425984 434176 0x3930c07830e4039e0c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
