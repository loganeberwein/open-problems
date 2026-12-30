import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S29

theorem a0 : check frOps (angleData 14501 400000 421 11250000) = true := by decide +kernel
theorem a1 : check frOps (angleData 362881 10000000 19 562500) = true := by decide +kernel
theorem a2 : check frOps (angleData 363201 10000000 17 562500) = true := by decide +kernel
theorem a3 : check frOps (angleData 11359 312500 1223 45000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 181873 5000000 1099 45000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 91013 2500000 331 9000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 364401 10000000 743 22500000) = true := by decide +kernel
theorem a7 : check frOps (angleData 72943 2000000 67 2250000) = true := by decide +kernel
theorem a8 : check frOps (angleData 182499 5000000 1207 45000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 365333 10000000 113 2812500) = true := by decide +kernel
theorem a10 : check frOps (angleData 73143 2000000 163 4500000) = true := by decide +kernel
theorem a11 : check frOps (angleData 366059 10000000 733 22500000) = true := by decide +kernel
theorem a12 : check frOps (angleData 11449 312500 263 9000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 183323 5000000 1187 45000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 14679 400000 887 22500000) = true := by decide +kernel
theorem a15 : check frOps (angleData 7347 200000 1601 45000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 45961 1250000 1441 45000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 45999 1250000 259 9000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 73653 2000000 581 22500000) = true := by decide +kernel
theorem a19 : check frOps (angleData 92147 2500000 349 9000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 92239 2500000 1567 45000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 369287 10000000 353 11250000) = true := by decide +kernel
theorem a22 : check frOps (angleData 73917 2000000 127 4500000) = true := by decide +kernel
theorem a23 : check frOps (angleData 369853 10000000 571 22500000) = true := by decide +kernel
theorem a24 : check frOps (angleData 370171 10000000 43 1125000) = true := by decide +kernel
theorem a25 : check frOps (angleData 185267 5000000 1547 45000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 18543 500000 1387 45000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 371153 10000000 1 36000) = true := by decide +kernel
theorem a28 : check frOps (angleData 371249 10000000 21481 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 371533 10000000 3883 144000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 37187 1000000 29113 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 186127 5000000 26183 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(14501, 400000, 421, 11250000),
   (362881, 10000000, 19, 562500),
   (363201, 10000000, 17, 562500),
   (11359, 312500, 1223, 45000000),
   (181873, 5000000, 1099, 45000000),
   (91013, 2500000, 331, 9000000),
   (364401, 10000000, 743, 22500000),
   (72943, 2000000, 67, 2250000),
   (182499, 5000000, 1207, 45000000),
   (365333, 10000000, 113, 2812500),
   (73143, 2000000, 163, 4500000),
   (366059, 10000000, 733, 22500000),
   (11449, 312500, 263, 9000000),
   (183323, 5000000, 1187, 45000000),
   (14679, 400000, 887, 22500000),
   (7347, 200000, 1601, 45000000),
   (45961, 1250000, 1441, 45000000),
   (45999, 1250000, 259, 9000000),
   (73653, 2000000, 581, 22500000),
   (92147, 2500000, 349, 9000000),
   (92239, 2500000, 1567, 45000000),
   (369287, 10000000, 353, 11250000),
   (73917, 2000000, 127, 4500000),
   (369853, 10000000, 571, 22500000),
   (370171, 10000000, 43, 1125000),
   (185267, 5000000, 1547, 45000000),
   (18543, 500000, 1387, 45000000),
   (371153, 10000000, 1, 36000),
   (371249, 10000000, 21481, 720000000),
   (371533, 10000000, 3883, 144000000),
   (37187, 1000000, 29113, 720000000),
   (186127, 5000000, 26183, 720000000)]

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

end SquareCover.Layer.Side.Data.S29
