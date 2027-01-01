import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2466 : run (boxR T) 60 1900544 589824 65536 65536 122880 131072 0x41e0241c3901381070e70c824321e0c8421c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2467 : run (boxR T) 60 1867776 720896 32768 65536 122880 126976 0x210c381304e4c304e0c39027830e0c390830e70c38420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2468 : run (boxR T) 60 1933312 720896 32768 65536 122880 126976 0x209c082780c383270321e700827021e1e0c9038304e4c30e04c139381304e024c139304c13830e4039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
