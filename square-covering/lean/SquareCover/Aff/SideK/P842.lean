import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2431 : run (boxR T) 60 1703936 917504 131072 131072 139264 147456 0x2039038409c0830e7803830e7030e01c079e70107813240c38301e70407009e00e1c9e002701e1c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2432 : run (boxR T) 60 1966080 786432 131072 262144 139264 147456 0x301e10383024e704130241e0841c100e79e013b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2433 : run (boxR T) 60 262144 1572864 262144 524288 139264 147456 0x30e021c090827b0c830ee01c8108272c0e0210827bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
