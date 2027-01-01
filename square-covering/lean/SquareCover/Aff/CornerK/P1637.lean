import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4336 : run (boxR T) 60 655360 131072 131072 131072 327680 335872 0x30e04c09390830e7024c1382093041e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4337 : run (boxR T) 60 589824 393216 65536 131072 327680 335872 0x30e0c390c3830e70c3830e4209e0c3830e430e0c39c30e0c39082790c824209c20908278209082708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4338 : run (boxR T) 60 720896 327680 65536 65536 327680 335872 0x30e0c39070c3830e40e0c39e0c3830e40e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
