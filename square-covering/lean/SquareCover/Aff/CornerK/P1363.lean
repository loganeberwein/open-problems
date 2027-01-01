import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3645 : run (boxR T) 60 1441792 786432 131072 262144 278528 286720 0xe0c39038270c3830e4301e0c39e038240e09c3041e0c390c107830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3646 : run (boxR T) 60 1703936 131072 131072 131072 278528 286720 0x701e01c39082430e0c39c10c82782090c3832704209e70c3830e410827041e0421c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3647 : run (boxR T) 60 1703936 393216 131072 131072 278528 286720 0x70e0c390c13830e70c8240701e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
