import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p193 : run (boxS T true false) 60 1769472 2621440 589824 524288 32768 40960 0x1304209e0824209c2090827b03824209c320c390380e780e0908270c3830e4ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p194 : run (boxS T true false) 60 3538944 2621440 1179648 524288 32768 40960 0x30e0c9070841e0c3b041c13830ee04c13830ec1304e0c0827ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p195 : run (boxS T true false) 60 589824 2621440 589824 524288 40960 49152 0x1e0390c3830e7041c209381304e4e0cb04c382e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
