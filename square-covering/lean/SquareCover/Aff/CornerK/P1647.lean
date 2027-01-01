import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4363 : run (boxR T) 60 1900544 131072 65536 131072 327680 335872 0x2013908270c3830e4209e0c13813041e4320c39c10704e041c079038304e7902421c09027820c3908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4364 : run (boxR T) 60 2031616 131072 65536 131072 327680 335872 0x320c3908270830e4209e0c38130e430e0c39c30e0c390c3830e79082409c20908278320c390830e70830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
