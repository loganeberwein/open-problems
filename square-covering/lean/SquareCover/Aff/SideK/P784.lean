import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2266 : run (boxR T) 60 1245184 1703936 65536 131072 98304 106496 0x21070078404e1e0c901381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2267 : run (boxR T) 60 1114112 1900544 65536 65536 98304 106496 0x3084209e00790421c209027807084209e7081027241e001e1c10720c1079084209c8107024e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2268 : run (boxR T) 60 1114112 2031616 65536 65536 98304 106496 0x21007827041c804e4132041c9e0c01e090c107801e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2269 : run (boxR T) 60 1245184 1966080 65536 131072 98304 106496 0xe0903827 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
