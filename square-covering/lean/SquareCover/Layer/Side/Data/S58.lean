import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S58

theorem a0 : check frOps (angleData 391477 2000000 11383 45000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 1960547 10000000 683 1800000) = true := by decide +kernel
theorem a2 : check frOps (angleData 1965291 10000000 25621 45000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 246551 1250000 1201 1406250) = true := by decide +kernel
theorem a4 : check frOps (angleData 495771 2500000 14413 11250000) = true := by decide +kernel
theorem a5 : check frOps (angleData 1999099 10000000 86483 45000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 1011561 5000000 32431 11250000) = true := by decide +kernel
theorem a7 : check frOps (angleData 512627 2500000 467 180000) = true := by decide +kernel
theorem a8 : check frOps (angleData 415031 2000000 105073 45000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 2097337 10000000 18913 9000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 2117301 10000000 85111 45000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 2140943 10000000 127667 45000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 1083947 5000000 28723 11250000) = true := by decide +kernel
theorem a13 : check frOps (angleData 2178163 10000000 35857 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 2178787 10000000 53999 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 544931 2500000 80929 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 2181129 10000000 121391 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 2183237 10000000 182161 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 2733 12500 273311 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 438229 2000000 409969 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 1099131 5000000 614879 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 1104469 5000000 184493 144000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 2224953 10000000 276739 144000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 224321 1000000 1245313 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 2259641 10000000 1120751 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 2279099 10000000 1681201 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 2301281 10000000 1513007 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 580311 2500000 272333 144000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 2339211 10000000 1225583 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 2355381 10000000 1102897 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 2369933 10000000 992591 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 238303 1000000 893377 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(391477, 2000000, 11383, 45000000),
   (1960547, 10000000, 683, 1800000),
   (1965291, 10000000, 25621, 45000000),
   (246551, 1250000, 1201, 1406250),
   (495771, 2500000, 14413, 11250000),
   (1999099, 10000000, 86483, 45000000),
   (1011561, 5000000, 32431, 11250000),
   (512627, 2500000, 467, 180000),
   (415031, 2000000, 105073, 45000000),
   (2097337, 10000000, 18913, 9000000),
   (2117301, 10000000, 85111, 45000000),
   (2140943, 10000000, 127667, 45000000),
   (1083947, 5000000, 28723, 11250000),
   (2178163, 10000000, 35857, 720000000),
   (2178787, 10000000, 53999, 720000000),
   (544931, 2500000, 80929, 720000000),
   (2181129, 10000000, 121391, 720000000),
   (2183237, 10000000, 182161, 720000000),
   (2733, 12500, 273311, 720000000),
   (438229, 2000000, 409969, 720000000),
   (1099131, 5000000, 614879, 720000000),
   (1104469, 5000000, 184493, 144000000),
   (2224953, 10000000, 276739, 144000000),
   (224321, 1000000, 1245313, 720000000),
   (2259641, 10000000, 1120751, 720000000),
   (2279099, 10000000, 1681201, 720000000),
   (2301281, 10000000, 1513007, 720000000),
   (580311, 2500000, 272333, 144000000),
   (2339211, 10000000, 1225583, 720000000),
   (2355381, 10000000, 1102897, 720000000),
   (2369933, 10000000, 992591, 720000000),
   (238303, 1000000, 893377, 720000000)]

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

end SquareCover.Layer.Side.Data.S58
