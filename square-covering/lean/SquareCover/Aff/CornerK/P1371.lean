import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3667 : run (boxR T) 60 458752 1245184 65536 65536 278528 286720 0x20908270078301e407041e01c108279e08240e039c301e0c07901c20908278107082421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3668 : run (boxR T) 60 327680 1376256 65536 65536 278528 282624 0x3009e0c0827901c209082780270824209e70824209c209382090827084e420930e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
