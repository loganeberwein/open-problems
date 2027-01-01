import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1977 : run (boxR T) 60 1966080 262144 131072 262144 65536 73728 0x721030e4c20c393830e0c3930c3830e4e70420c3930830e4e0c383241c30e1079e0c3830e41c30e0c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1978 : run (boxR T) 60 1638400 655360 65536 131072 65536 73728 0x30e090c13830e70c38241304e0c39e0430e09c10c380e7904c138039308304e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1979 : run (boxR T) 60 1769472 655360 65536 131072 65536 73728 0x2100e708240e0c39e0430e09c10c382790c381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
