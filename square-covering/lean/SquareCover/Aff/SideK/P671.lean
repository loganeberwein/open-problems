import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1932 : run (boxR T) 60 327680 655360 65536 131072 65536 73728 0x20c9007270e0c8070e41072041c9c079041c10781072041c904c820902727041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1933 : run (boxR T) 60 458752 589824 65536 65536 65536 73728 0x108701078041e410270409e00908279e020902724024c9c041e10209082780824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1934 : run (boxR T) 60 458752 720896 65536 65536 65536 73728 0x30380e401e01079e041c810724024209c9c007879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
