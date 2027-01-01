import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2203 : run (boxR T) 60 589824 1900544 65536 65536 90112 98304 0x1010387870824209c8210827041e4209082720824209c139e0041e02090827908421c10780824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2204 : run (boxR T) 60 589824 2031616 65536 65536 90112 98304 0x21c38041e420908270e01c1079e0041e101078021e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2205 : run (boxR T) 60 720896 1966080 65536 131072 90112 98304 0x10c3827 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2206 : run (boxR T) 60 851968 1703936 65536 131072 90112 98304 0x7041e0c0790c3840c9c30e1027810c3870430e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
