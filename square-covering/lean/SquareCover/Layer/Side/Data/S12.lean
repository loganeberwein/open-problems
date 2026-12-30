import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S12

theorem a0 : check frOps (angleData 122843 5000000 3167 180000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 245853 10000000 569 36000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 246003 10000000 511 36000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 123069 5000000 461 36000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 246259 10000000 2051 180000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 123201 5000000 3097 180000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 49313 2000000 2771 180000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 246711 10000000 497 36000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 246843 10000000 2267 180000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 247 10000 677 36000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 247179 10000000 3059 180000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 12367 500000 2737 180000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 61871 2500000 2447 180000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 247613 10000000 2197 180000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 123883 5000000 3311 180000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 247941 10000000 2989 180000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 248099 10000000 2699 180000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 248241 10000000 2413 180000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 15523 625000 2159 180000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 124259 5000000 3241 180000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 248689 10000000 583 36000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 248843 10000000 2629 180000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 124491 5000000 19 1440000) = true := by decide +kernel
theorem a23 : check frOps (angleData 249107 10000000 17 1440000) = true := by decide +kernel
theorem a24 : check frOps (angleData 49851 2000000 3203 180000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 15589 625000 2881 180000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 31197 1250000 2591 180000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 15607 625000 461 36000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 124917 5000000 2087 180000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 249979 10000000 3133 180000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 7817 312500 2807 180000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 62573 2500000 2521 180000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(122843, 5000000, 3167, 180000000),
   (245853, 10000000, 569, 36000000),
   (246003, 10000000, 511, 36000000),
   (123069, 5000000, 461, 36000000),
   (246259, 10000000, 2051, 180000000),
   (123201, 5000000, 3097, 180000000),
   (49313, 2000000, 2771, 180000000),
   (246711, 10000000, 497, 36000000),
   (246843, 10000000, 2267, 180000000),
   (247, 10000, 677, 36000000),
   (247179, 10000000, 3059, 180000000),
   (12367, 500000, 2737, 180000000),
   (61871, 2500000, 2447, 180000000),
   (247613, 10000000, 2197, 180000000),
   (123883, 5000000, 3311, 180000000),
   (247941, 10000000, 2989, 180000000),
   (248099, 10000000, 2699, 180000000),
   (248241, 10000000, 2413, 180000000),
   (15523, 625000, 2159, 180000000),
   (124259, 5000000, 3241, 180000000),
   (248689, 10000000, 583, 36000000),
   (248843, 10000000, 2629, 180000000),
   (124491, 5000000, 19, 1440000),
   (249107, 10000000, 17, 1440000),
   (49851, 2000000, 3203, 180000000),
   (15589, 625000, 2881, 180000000),
   (31197, 1250000, 2591, 180000000),
   (15607, 625000, 461, 36000000),
   (124917, 5000000, 2087, 180000000),
   (249979, 10000000, 3133, 180000000),
   (7817, 312500, 2807, 180000000),
   (62573, 2500000, 2521, 180000000)]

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

end SquareCover.Layer.Side.Data.S12
