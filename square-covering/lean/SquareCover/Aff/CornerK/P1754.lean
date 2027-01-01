import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4642 : run (boxR T) 60 393216 1441792 131072 131072 352256 360448 0x30e0c390c8270c830e4209e082421c20908790841c2107810704e70830e4209c20c9082782090708241e4107041e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4643 : run (boxR T) 60 131072 1835008 131072 262144 352256 360448 0x30e0c390c3810701e70c3830e430e0c39e041c078107041e4107041e0420c9c10279c30e041c079041c0781027041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
