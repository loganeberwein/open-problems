import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S9

theorem a0 : check frOps (angleData 232367 10000000 367 36000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 116247 5000000 2737 180000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 116319 5000000 2447 180000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 232767 10000000 2197 180000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 232883 10000000 1979 180000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 233021 10000000 2989 180000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 233179 10000000 2699 180000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 233321 10000000 2413 180000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 29181 1250000 2159 180000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 116781 5000000 389 36000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 233697 10000000 583 36000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 233851 10000000 2629 180000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 23399 1000000 19 1440000) = true := by decide +kernel
theorem a13 : check frOps (angleData 46823 2000000 17 1440000) = true := by decide +kernel
theorem a14 : check frOps (angleData 234227 10000000 1907 180000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 5859 250000 2881 180000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 14657 625000 2591 180000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 29331 1250000 461 36000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 23477 1000000 2087 180000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 367 15625 1873 180000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 23501 1000000 2807 180000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 117579 5000000 2521 180000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 235291 10000000 2267 180000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 235411 10000000 2053 180000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 235553 10000000 3059 180000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 47143 2000000 2773 180000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 235861 10000000 2483 180000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 29499 1250000 2233 180000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 23611 1000000 403 36000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 189 8000 121 7200000) = true := by decide +kernel
theorem a30 : check frOps (angleData 236409 10000000 2699 180000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 236551 10000000 2413 180000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(232367, 10000000, 367, 36000000),
   (116247, 5000000, 2737, 180000000),
   (116319, 5000000, 2447, 180000000),
   (232767, 10000000, 2197, 180000000),
   (232883, 10000000, 1979, 180000000),
   (233021, 10000000, 2989, 180000000),
   (233179, 10000000, 2699, 180000000),
   (233321, 10000000, 2413, 180000000),
   (29181, 1250000, 2159, 180000000),
   (116781, 5000000, 389, 36000000),
   (233697, 10000000, 583, 36000000),
   (233851, 10000000, 2629, 180000000),
   (23399, 1000000, 19, 1440000),
   (46823, 2000000, 17, 1440000),
   (234227, 10000000, 1907, 180000000),
   (5859, 250000, 2881, 180000000),
   (14657, 625000, 2591, 180000000),
   (29331, 1250000, 461, 36000000),
   (23477, 1000000, 2087, 180000000),
   (367, 15625, 1873, 180000000),
   (23501, 1000000, 2807, 180000000),
   (117579, 5000000, 2521, 180000000),
   (235291, 10000000, 2267, 180000000),
   (235411, 10000000, 2053, 180000000),
   (235553, 10000000, 3059, 180000000),
   (47143, 2000000, 2773, 180000000),
   (235861, 10000000, 2483, 180000000),
   (29499, 1250000, 2233, 180000000),
   (23611, 1000000, 403, 36000000),
   (189, 8000, 121, 7200000),
   (236409, 10000000, 2699, 180000000),
   (236551, 10000000, 2413, 180000000)]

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

end SquareCover.Layer.Side.Data.S9
