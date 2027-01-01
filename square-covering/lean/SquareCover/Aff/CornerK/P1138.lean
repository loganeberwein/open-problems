import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3046 : run (boxR T) 60 458752 1179648 65536 131072 204800 212992 0x20c9082708242039e0c83240e0c39c20390c3802700e0c39e790824209c209082782039080e703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3047 : run (boxR T) 60 393216 1441792 131072 131072 204800 212992 0x30409e041c2090827904209c209027820908270824209e708241c107810870e4090270421e08421c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
