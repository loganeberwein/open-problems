import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2843 : run (boxR T) 60 1441792 1835008 131072 262144 163840 172032 0x209082708242039e082409c20c3903830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2844 : run (boxR T) 60 1703936 1310720 131072 262144 163840 172032 0x3201c1390830e70c3830e420c139e0c3810870421e40c3907030e41e0c39c30e041c07903241c0907830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
