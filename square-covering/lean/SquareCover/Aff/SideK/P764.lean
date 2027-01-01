import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2208 : run (boxR T) 60 262144 1310720 262144 262144 90112 98304 0x20c390270c80907024e420c9e00e0079c2090327b0409c090827807041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2209 : run (boxR T) 60 131072 1835008 131072 262144 90112 98304 0x32090c832720430e1c0c387b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2210 : run (boxR T) 60 393216 1835008 131072 262144 90112 98304 0x824209c90093270041e01079e0430e1c0824209e0108279009c20902780c3827082430e09e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2211 : run (boxR T) 60 655360 1179648 131072 131072 90112 98304 0x7041e009079041c1078041e70107241e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
