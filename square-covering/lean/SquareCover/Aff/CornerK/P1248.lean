import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3335 : run (boxR T) 60 1835008 1572864 262144 524288 245760 253952 0x320c390270824209e0c3b08242039c090c3830e781308241ee01c078108704209ec0701e04209c1087bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3336 : run (boxR T) 60 131072 262144 131072 262144 253952 262144 0xe0c1390270c381304e4039e041c13b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3337 : run (boxR T) 60 393216 262144 131072 262144 253952 262144 0x30e02409c10790c3809027041e70830e420c9e0c3809027041e432041c39c20c908327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
