import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4325 : run (boxR T) 60 2031616 2031616 65536 65536 319488 327680 0x70421e0390c107830e701c078070e430e0841c079e08430e09c0e090c0780e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4326 : run (boxR T) 60 131072 262144 131072 262144 327680 335872 0x30e0c39041c381070e70c8324320c39e0c3830e430e0c9c30e0c390827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4327 : run (boxR T) 60 393216 131072 131072 131072 327680 335872 0x10704e041c3903830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
