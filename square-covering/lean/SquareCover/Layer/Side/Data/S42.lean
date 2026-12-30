import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S42

theorem a0 : check frOps (angleData 559813 10000000 427 5760000) = true := by decide +kernel
theorem a1 : check frOps (angleData 560517 10000000 48001 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 11223 200000 43151 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 5619 100000 64849 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 112551 2000000 58271 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 140881 2500000 10493 144000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 70527 1250000 47183 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 282419 5000000 8477 144000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 22623 400000 63743 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 35401 625000 57361 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 141793 2500000 51503 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 141963 2500000 46417 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 35529 625000 41711 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 569189 10000000 62689 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 17813 312500 56399 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 14269 250000 50737 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 571429 10000000 45599 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 572221 10000000 68449 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 143281 2500000 61583 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 573937 10000000 55489 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 574669 10000000 49919 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 575327 10000000 44833 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 288053 5000000 67343 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 115399 2000000 60673 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 115559 2000000 54527 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 289257 5000000 49009 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 579161 10000000 44159 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 72491 1250000 66289 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 290401 5000000 59567 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 145397 2500000 53617 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 72787 1250000 9667 144000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 582933 10000000 43393 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(559813, 10000000, 427, 5760000),
   (560517, 10000000, 48001, 720000000),
   (11223, 200000, 43151, 720000000),
   (5619, 100000, 64849, 720000000),
   (112551, 2000000, 58271, 720000000),
   (140881, 2500000, 10493, 144000000),
   (70527, 1250000, 47183, 720000000),
   (282419, 5000000, 8477, 144000000),
   (22623, 400000, 63743, 720000000),
   (35401, 625000, 57361, 720000000),
   (141793, 2500000, 51503, 720000000),
   (141963, 2500000, 46417, 720000000),
   (35529, 625000, 41711, 720000000),
   (569189, 10000000, 62689, 720000000),
   (17813, 312500, 56399, 720000000),
   (14269, 250000, 50737, 720000000),
   (571429, 10000000, 45599, 720000000),
   (572221, 10000000, 68449, 720000000),
   (143281, 2500000, 61583, 720000000),
   (573937, 10000000, 55489, 720000000),
   (574669, 10000000, 49919, 720000000),
   (575327, 10000000, 44833, 720000000),
   (288053, 5000000, 67343, 720000000),
   (115399, 2000000, 60673, 720000000),
   (115559, 2000000, 54527, 720000000),
   (289257, 5000000, 49009, 720000000),
   (579161, 10000000, 44159, 720000000),
   (72491, 1250000, 66289, 720000000),
   (290401, 5000000, 59567, 720000000),
   (145397, 2500000, 53617, 720000000),
   (72787, 1250000, 9667, 144000000),
   (582933, 10000000, 43393, 720000000)]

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

end SquareCover.Layer.Side.Data.S42
