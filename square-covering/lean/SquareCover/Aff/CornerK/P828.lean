import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2207 : run (boxR T) 60 983040 1703936 65536 131072 90112 98304 0x10701e0824209c8108702409e4090272084209c9c390c384039c30e1030e7808243209c90c3801c907270430e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2208 : run (boxR T) 60 851968 1966080 65536 131072 90112 98304 0x2090827 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2209 : run (boxR T) 60 983040 1900544 65536 65536 90112 98304 0x932084209c90209027272041c0902780421e421087201c20908279c139 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
