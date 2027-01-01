import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2845 : run (boxR T) 60 1966080 1179648 131072 131072 163840 172032 0x70e024209c10382790830e41c20c3908782107041e70c3810c870421e40c39087030e41e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2846 : run (boxR T) 60 1966080 1441792 131072 131072 163840 172032 0x20c390830e70380e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2847 : run (boxR T) 60 1835008 1835008 262144 262144 163840 172032 0x107041e04209c1027b041c090827821038270241ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2848 : run (boxR T) 60 262144 262144 262144 262144 172032 180224 0x20908270824209e0824209c0907b08241c2090781304ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
