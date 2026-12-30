import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S27

theorem a0 : check frOps (angleData 343493 10000000 143 5625000) = true := by decide +kernel
theorem a1 : check frOps (angleData 171867 5000000 41 1800000) = true := by decide +kernel
theorem a2 : check frOps (angleData 344019 10000000 77 2250000) = true := by decide +kernel
theorem a3 : check frOps (angleData 43043 1250000 277 9000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 344637 10000000 313 11250000) = true := by decide +kernel
theorem a5 : check frOps (angleData 344901 10000000 281 11250000) = true := by decide +kernel
theorem a6 : check frOps (angleData 172569 5000000 1009 45000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 345419 10000000 19 562500) = true := by decide +kernel
theorem a8 : check frOps (angleData 345739 10000000 17 562500) = true := by decide +kernel
theorem a9 : check frOps (angleData 173013 5000000 1223 45000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 86571 2500000 1099 45000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 34659 1000000 331 9000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 346939 10000000 743 22500000) = true := by decide +kernel
theorem a13 : check frOps (angleData 347253 10000000 67 2250000) = true := by decide +kernel
theorem a14 : check frOps (angleData 21721 625000 1207 45000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 347791 10000000 17 703125) = true := by decide +kernel
theorem a16 : check frOps (angleData 348093 10000000 163 4500000) = true := by decide +kernel
theorem a17 : check frOps (angleData 348437 10000000 733 22500000) = true := by decide +kernel
theorem a18 : check frOps (angleData 174373 5000000 263 9000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 10907 312500 1187 45000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 174637 5000000 1063 45000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 34957 1000000 1601 45000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 87477 2500000 1441 45000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 87553 2500000 259 9000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 70097 2000000 581 22500000) = true := by decide +kernel
theorem a25 : check frOps (angleData 35073 1000000 1043 45000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 17551 500000 1567 45000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 351351 10000000 353 11250000) = true := by decide +kernel
theorem a28 : check frOps (angleData 351649 10000000 127 4500000) = true := by decide +kernel
theorem a29 : check frOps (angleData 351917 10000000 571 22500000) = true := by decide +kernel
theorem a30 : check frOps (angleData 176079 5000000 1027 45000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 88111 2500000 1547 45000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(343493, 10000000, 143, 5625000),
   (171867, 5000000, 41, 1800000),
   (344019, 10000000, 77, 2250000),
   (43043, 1250000, 277, 9000000),
   (344637, 10000000, 313, 11250000),
   (344901, 10000000, 281, 11250000),
   (172569, 5000000, 1009, 45000000),
   (345419, 10000000, 19, 562500),
   (345739, 10000000, 17, 562500),
   (173013, 5000000, 1223, 45000000),
   (86571, 2500000, 1099, 45000000),
   (34659, 1000000, 331, 9000000),
   (346939, 10000000, 743, 22500000),
   (347253, 10000000, 67, 2250000),
   (21721, 625000, 1207, 45000000),
   (347791, 10000000, 17, 703125),
   (348093, 10000000, 163, 4500000),
   (348437, 10000000, 733, 22500000),
   (174373, 5000000, 263, 9000000),
   (10907, 312500, 1187, 45000000),
   (174637, 5000000, 1063, 45000000),
   (34957, 1000000, 1601, 45000000),
   (87477, 2500000, 1441, 45000000),
   (87553, 2500000, 259, 9000000),
   (70097, 2000000, 581, 22500000),
   (35073, 1000000, 1043, 45000000),
   (17551, 500000, 1567, 45000000),
   (351351, 10000000, 353, 11250000),
   (351649, 10000000, 127, 4500000),
   (351917, 10000000, 571, 22500000),
   (176079, 5000000, 1027, 45000000),
   (88111, 2500000, 1547, 45000000)]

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

end SquareCover.Layer.Side.Data.S27
