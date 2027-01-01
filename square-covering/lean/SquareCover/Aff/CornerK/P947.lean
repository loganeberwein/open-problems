import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2537 : run (boxR T) 60 655360 786432 131072 262144 131072 139264 0x1304e0409c0790701c078070e40e039e0209c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2538 : run (boxR T) 60 917504 786432 131072 262144 131072 139264 0xe4c0e0c939070324c2138209304e41e010701e009c0279c01c0780727b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2539 : run (boxR T) 60 1310720 262144 262144 262144 131072 139264 0x21087084209e0430e0c39c2090c3830e7b0824209c3809083270209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
