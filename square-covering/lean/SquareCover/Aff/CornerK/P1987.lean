import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5247 : run (boxR T) 60 1441792 1835008 131072 262144 409600 417792 0x20908270430e0c39e0824209c0e04c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5248 : run (boxR T) 60 1703936 1310720 131072 262144 409600 417792 0x2090830e7082420c9e082430e0c39c2090c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5249 : run (boxR T) 60 1966080 1310720 131072 262144 409600 417792 0x702039e021c380e40e039080e70c840e0c39e08430e0c39c0c83279c30e0c390321c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5250 : run (boxR T) 60 1835008 1835008 262144 262144 409600 417792 0x701e041c13b041c107830209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
