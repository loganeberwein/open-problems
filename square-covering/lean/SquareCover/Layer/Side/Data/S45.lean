import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S45

theorem a0 : check frOps (angleData 319023 5000000 11683 144000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 127653 2000000 449 9000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 638889 10000000 3371 45000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 319913 5000000 2531 22500000) = true := by decide +kernel
theorem a4 : check frOps (angleData 320447 5000000 91 900000) = true := by decide +kernel
theorem a5 : check frOps (angleData 128371 2000000 4099 45000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 4017 62500 1843 22500000) = true := by decide +kernel
theorem a7 : check frOps (angleData 321749 5000000 829 11250000) = true := by decide +kernel
theorem a8 : check frOps (angleData 644419 10000000 4973 45000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 645469 10000000 4477 45000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 323207 5000000 1007 11250000) = true := by decide +kernel
theorem a11 : check frOps (angleData 20227 312500 1811 22500000) = true := by decide +kernel
theorem a12 : check frOps (angleData 648029 10000000 3263 45000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 129787 2000000 4891 45000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 40623 625000 2203 22500000) = true := by decide +kernel
theorem a15 : check frOps (angleData 325449 5000000 991 11250000) = true := by decide +kernel
theorem a16 : check frOps (angleData 130347 2000000 3569 45000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 326363 5000000 107 900000) = true := by decide +kernel
theorem a18 : check frOps (angleData 130771 2000000 4811 45000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 654871 10000000 4333 45000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 131157 2000000 3893 45000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 656607 10000000 701 9000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 657581 10000000 5261 45000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 164673 2500000 2369 22500000) = true := by decide +kernel
theorem a24 : check frOps (angleData 164923 2500000 2131 22500000) = true := by decide +kernel
theorem a25 : check frOps (angleData 660591 10000000 3829 45000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 3307 50000 863 11250000) = true := by decide +kernel
theorem a27 : check frOps (angleData 662359 10000000 5179 45000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 165863 2500000 2329 22500000) = true := by decide +kernel
theorem a29 : check frOps (angleData 132887 2000000 4189 45000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 665319 10000000 3767 45000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 333183 5000000 707 5625000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(319023, 5000000, 11683, 144000000),
   (127653, 2000000, 449, 9000000),
   (638889, 10000000, 3371, 45000000),
   (319913, 5000000, 2531, 22500000),
   (320447, 5000000, 91, 900000),
   (128371, 2000000, 4099, 45000000),
   (4017, 62500, 1843, 22500000),
   (321749, 5000000, 829, 11250000),
   (644419, 10000000, 4973, 45000000),
   (645469, 10000000, 4477, 45000000),
   (323207, 5000000, 1007, 11250000),
   (20227, 312500, 1811, 22500000),
   (648029, 10000000, 3263, 45000000),
   (129787, 2000000, 4891, 45000000),
   (40623, 625000, 2203, 22500000),
   (325449, 5000000, 991, 11250000),
   (130347, 2000000, 3569, 45000000),
   (326363, 5000000, 107, 900000),
   (130771, 2000000, 4811, 45000000),
   (654871, 10000000, 4333, 45000000),
   (131157, 2000000, 3893, 45000000),
   (656607, 10000000, 701, 9000000),
   (657581, 10000000, 5261, 45000000),
   (164673, 2500000, 2369, 22500000),
   (164923, 2500000, 2131, 22500000),
   (660591, 10000000, 3829, 45000000),
   (3307, 50000, 863, 11250000),
   (662359, 10000000, 5179, 45000000),
   (165863, 2500000, 2329, 22500000),
   (132887, 2000000, 4189, 45000000),
   (665319, 10000000, 3767, 45000000),
   (333183, 5000000, 707, 5625000)]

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

end SquareCover.Layer.Side.Data.S45
