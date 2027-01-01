import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3361 : run (boxR T) 60 720896 851968 65536 65536 258048 262144 0x209038270c0380e7830209e40380e70c3830e4320c39e0209c0e0390c83279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3362 : run (boxR T) 60 720896 983040 65536 65536 253952 262144 0x108708240e09e041c2108279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3363 : run (boxR T) 60 851968 589824 65536 65536 253952 262144 0x107021082780240e09e41070824209e01c20908279e041c0824209e0210382790c0e09082780902708240e1e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3364 : run (boxR T) 60 851968 720896 65536 65536 253952 262144 0x107084209e01c108279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
