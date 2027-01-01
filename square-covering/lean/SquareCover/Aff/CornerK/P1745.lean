import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4618 : run (boxR T) 60 1441792 131072 131072 131072 352256 360448 0x321082704209e04209c1390241c20907810708241e704c3830e420907009e0841c08279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4619 : run (boxR T) 60 1441792 393216 131072 131072 352256 360448 0x20390270c38324209e0c824209c20908790241c209087820907041e7082421c210782107041e4107041e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
