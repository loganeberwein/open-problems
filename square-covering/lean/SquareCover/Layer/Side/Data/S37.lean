import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S37

theorem a0 : check frOps (angleData 463941 10000000 797 20000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 464439 10000000 239 4000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 465007 10000000 1077 20000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 232759 5000000 967 20000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 232989 5000000 873 20000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 58299 1250000 783 20000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 233441 5000000 1177 20000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 467441 10000000 1059 20000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 58493 1250000 953 20000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 117099 2500000 171 4000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 468931 10000000 257 4000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 234771 5000000 1159 20000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 117523 2500000 1041 20000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 235293 5000000 187 4000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 47103 1000000 841 20000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 471557 10000000 1267 20000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 236079 5000000 1137 20000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 236349 5000000 1023 20000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 14787 312500 921 20000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 473621 10000000 827 20000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 474139 10000000 249 4000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 47473 1000000 1119 20000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 475261 10000000 201 4000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 475739 10000000 907 20000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 476169 10000000 813 20000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 238339 5000000 1223 20000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 477259 10000000 1101 20000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 238891 5000000 991 20000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 119563 2500000 889 20000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 59851 1250000 267 4000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 239721 5000000 1201 20000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 480013 10000000 1083 20000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(463941, 10000000, 797, 20000000),
   (464439, 10000000, 239, 4000000),
   (465007, 10000000, 1077, 20000000),
   (232759, 5000000, 967, 20000000),
   (232989, 5000000, 873, 20000000),
   (58299, 1250000, 783, 20000000),
   (233441, 5000000, 1177, 20000000),
   (467441, 10000000, 1059, 20000000),
   (58493, 1250000, 953, 20000000),
   (117099, 2500000, 171, 4000000),
   (468931, 10000000, 257, 4000000),
   (234771, 5000000, 1159, 20000000),
   (117523, 2500000, 1041, 20000000),
   (235293, 5000000, 187, 4000000),
   (47103, 1000000, 841, 20000000),
   (471557, 10000000, 1267, 20000000),
   (236079, 5000000, 1137, 20000000),
   (236349, 5000000, 1023, 20000000),
   (14787, 312500, 921, 20000000),
   (473621, 10000000, 827, 20000000),
   (474139, 10000000, 249, 4000000),
   (47473, 1000000, 1119, 20000000),
   (475261, 10000000, 201, 4000000),
   (475739, 10000000, 907, 20000000),
   (476169, 10000000, 813, 20000000),
   (238339, 5000000, 1223, 20000000),
   (477259, 10000000, 1101, 20000000),
   (238891, 5000000, 991, 20000000),
   (119563, 2500000, 889, 20000000),
   (59851, 1250000, 267, 4000000),
   (239721, 5000000, 1201, 20000000),
   (480013, 10000000, 1083, 20000000)]

theorem ok : ∀ x ∈ L, check frOps (angleData x.1 x.2.1 x.2.2.1 x.2.2.2) = true :=
  List.forall_mem_cons.2 ⟨a0,
  List.forall_mem_cons.2 ⟨a1,
  List.forall_mem_cons.2 ⟨a2,
  List.forall_mem_cons.2 ⟨a3,
  List.forall_mem_cons.2 ⟨a4,
  List.forall_mem_cons.2 ⟨a5,
  List.forall_mem_cons.2 ⟨a6,
  List.forall_mem_cons.2 ⟨a7,
  List.forall_mem_cons.2 ⟨a8,
  List.forall_mem_cons.2 ⟨a9,
  List.forall_mem_cons.2 ⟨a10,
  List.forall_mem_cons.2 ⟨a11,
  List.forall_mem_cons.2 ⟨a12,
  List.forall_mem_cons.2 ⟨a13,
  List.forall_mem_cons.2 ⟨a14,
  List.forall_mem_cons.2 ⟨a15,
  List.forall_mem_cons.2 ⟨a16,
  List.forall_mem_cons.2 ⟨a17,
  List.forall_mem_cons.2 ⟨a18,
  List.forall_mem_cons.2 ⟨a19,
  List.forall_mem_cons.2 ⟨a20,
  List.forall_mem_cons.2 ⟨a21,
  List.forall_mem_cons.2 ⟨a22,
  List.forall_mem_cons.2 ⟨a23,
  List.forall_mem_cons.2 ⟨a24,
  List.forall_mem_cons.2 ⟨a25,
  List.forall_mem_cons.2 ⟨a26,
  List.forall_mem_cons.2 ⟨a27,
  List.forall_mem_cons.2 ⟨a28,
  List.forall_mem_cons.2 ⟨a29,
  List.forall_mem_cons.2 ⟨a30,
  List.forall_mem_cons.2 ⟨a31,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end SquareCover.Layer.Side.Data.S37
