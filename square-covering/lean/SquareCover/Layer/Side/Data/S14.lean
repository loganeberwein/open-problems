import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S14

theorem a0 : check frOps (angleData 1277 50000 547 36000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 31943 1250000 2449 180000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 255673 10000000 439 36000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 127913 5000000 3313 180000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 256001 10000000 2987 180000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 256159 10000000 2701 180000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 256301 10000000 2411 180000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 256469 10000000 3637 180000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 256661 10000000 131 7200000) = true := by decide +kernel
theorem a9 : check frOps (angleData 256833 10000000 2917 180000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 256987 10000000 2627 180000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 128563 5000000 2377 180000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 257291 10000000 3563 180000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 257479 10000000 641 36000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 16103 625000 2879 180000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 1289 50000 2593 180000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 16121 625000 2303 180000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 258097 10000000 3493 180000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 258281 10000000 3131 180000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 129223 5000000 2809 180000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 129297 5000000 2519 180000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 258727 10000000 2269 180000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 51777 2000000 3419 180000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 51813 2000000 3061 180000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 259227 10000000 2771 180000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 259373 10000000 497 36000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 129773 5000000 3743 180000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 259743 10000000 3349 180000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 3249 125000 3023 180000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 260079 10000000 2701 180000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 130111 5000000 2447 180000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 32549 1250000 3673 180000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(1277, 50000, 547, 36000000),
   (31943, 1250000, 2449, 180000000),
   (255673, 10000000, 439, 36000000),
   (127913, 5000000, 3313, 180000000),
   (256001, 10000000, 2987, 180000000),
   (256159, 10000000, 2701, 180000000),
   (256301, 10000000, 2411, 180000000),
   (256469, 10000000, 3637, 180000000),
   (256661, 10000000, 131, 7200000),
   (256833, 10000000, 2917, 180000000),
   (256987, 10000000, 2627, 180000000),
   (128563, 5000000, 2377, 180000000),
   (257291, 10000000, 3563, 180000000),
   (257479, 10000000, 641, 36000000),
   (16103, 625000, 2879, 180000000),
   (1289, 50000, 2593, 180000000),
   (16121, 625000, 2303, 180000000),
   (258097, 10000000, 3493, 180000000),
   (258281, 10000000, 3131, 180000000),
   (129223, 5000000, 2809, 180000000),
   (129297, 5000000, 2519, 180000000),
   (258727, 10000000, 2269, 180000000),
   (51777, 2000000, 3419, 180000000),
   (51813, 2000000, 3061, 180000000),
   (259227, 10000000, 2771, 180000000),
   (259373, 10000000, 497, 36000000),
   (129773, 5000000, 3743, 180000000),
   (259743, 10000000, 3349, 180000000),
   (3249, 125000, 3023, 180000000),
   (260079, 10000000, 2701, 180000000),
   (130111, 5000000, 2447, 180000000),
   (32549, 1250000, 3673, 180000000)]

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

end SquareCover.Layer.Side.Data.S14
