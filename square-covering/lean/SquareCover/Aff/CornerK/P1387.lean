import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3709 : run (boxR T) 60 1114112 1114112 65536 65536 278528 286720 0x320241c139032703241e041c107830e4304e0c39c107201c0790c381301e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3710 : run (boxR T) 60 1114112 1245184 65536 65536 278528 286720 0x30e03904c380701e70832430e0c9e08401e09c32090c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3711 : run (boxR T) 60 1245184 1179648 65536 131072 278528 286720 0x210c3830e70c382421301e0c39e0421c10382790380e41c30e0c39082780e1070c380e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
