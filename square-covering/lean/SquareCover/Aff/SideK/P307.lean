import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p881 : run (boxS T true true) 60 3244032 8847360 294912 589824 24576 32768 0x209082708421e0824209c90824209c210878209082727041e08240e0c39c2138209087241072041c9c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p882 : run (boxS T true true) 60 3833856 7372800 294912 294912 24576 32768 0x902720824209c90824209c82090827270102780824209e402409e020908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
