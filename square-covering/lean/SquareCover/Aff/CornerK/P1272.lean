import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3400 : run (boxR T) 60 196608 1966080 65536 131072 253952 262144 0x1027084209e041c20908279084209c20900827804209e7820908270801e4041e01c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3401 : run (boxR T) 60 327680 1703936 65536 131072 253952 262144 0x102704209e041c2090827904209c2090210827804209e782090827007801e407041e01c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3402 : run (boxR T) 60 458752 1703936 65536 131072 253952 262144 0x7041e0c07904209c1027808270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
