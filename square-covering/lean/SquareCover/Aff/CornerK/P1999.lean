import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5279 : run (boxR T) 60 1376256 393216 65536 131072 417792 425984 0x2090270c38304e4209e03804e4209c1304e04c0790380e79082420c39c2090830e7820c390c3830e70830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5280 : run (boxR T) 60 1507328 393216 65536 131072 417792 425984 0x10708241e0824209c20908279082420c39c2090830e7820c390c3830e70830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
