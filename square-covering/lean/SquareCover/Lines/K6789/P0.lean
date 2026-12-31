import SquareCover.Lines.K6789Tab
namespace SquareCover.Lines.K6789
set_option maxRecDepth 1000000
theorem p0 : run3 T false false 60 0 1048576 0 1048576 0 16384 0x10704209e041c10827908241c209078209082708242039e70824209c107820908270824209e430e03902703241e0380e420c39c320c390c830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1 : run3 T false false 60 0 1048576 0 1048576 16384 32768 0x108270824209e04209c2090827904c13820930824e7041c80908270e41320830e41c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2 : run3 T false false 60 0 1048576 0 1048576 32768 49152 0x2090704e0824209c20900e7902703241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3 : run3 T false false 60 0 1048576 0 1048576 49152 65536 0x1320824c932 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Lines.K6789
