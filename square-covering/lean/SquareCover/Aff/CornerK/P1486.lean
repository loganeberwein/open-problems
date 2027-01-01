import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3951 : run (boxR T) 60 1703936 1179648 131072 131072 294912 303104 0x301e04c390c107830e7041c210878301e42108708240e09e041c10879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3952 : run (boxR T) 60 1638400 1441792 65536 131072 294912 303104 0x30e0c390830e70c1380e42039e082430e09c210827904c21087820c3907083241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
