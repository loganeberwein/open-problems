import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2428 : run (boxR T) 60 1310720 786432 262144 262144 139264 147456 0x10321c8701e0c3830e4c320938320c390708324e4c09304e084c393b041c093830e0c39083270c38420c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2429 : run (boxR T) 60 1835008 262144 262144 262144 139264 147456 0x20c13b04c803930c07830e4304e039ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2430 : run (boxR T) 60 1703936 655360 131072 131072 139264 147456 0xe4c0e04c039393907004e4c3024e084c39380930e0c84c3930c3830e4e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
