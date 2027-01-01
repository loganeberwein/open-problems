import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2269 : run (boxR T) 60 720896 1703936 65536 131072 98304 106496 0x30e10704c024e008790c804e78001e1e4024e00e108279e041304e1c104c1387901c3201390278130210278240e01079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2270 : run (boxR T) 60 589824 1900544 65536 65536 98304 102400 0x82420c9e021082790041e1c20c90832780824107209e704c80902724e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
