import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S48

theorem a0 : check frOps (angleData 368607 5000000 571 5625000) = true := by decide +kernel
theorem a1 : check frOps (angleData 369089 5000000 1027 11250000) = true := by decide +kernel
theorem a2 : check frOps (angleData 739319 10000000 6161 45000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 37031 500000 1387 11250000) = true := by decide +kernel
theorem a4 : check frOps (angleData 741791 10000000 4991 45000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 148569 2000000 899 9000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 744093 10000000 6737 45000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 149103 2000000 6061 45000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 149359 2000000 5459 45000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 747947 10000000 4909 45000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 748983 10000000 883 9000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 75021 1000000 1657 11250000) = true := by decide +kernel
theorem a12 : check frOps (angleData 751609 10000000 5963 45000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 188217 2500000 671 5625000) = true := by decide +kernel
theorem a14 : check frOps (angleData 754001 10000000 4829 45000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 754613 10000000 3993 80000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 755237 10000000 5991 80000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 756173 10000000 1797 16000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 18931 250000 8087 80000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 94813 1250000 12137 80000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 151989 2000000 10919 80000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 380621 5000000 9833 80000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 762409 10000000 8839 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 763459 10000000 7961 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 764703 10000000 11943 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 766121 10000000 2149 16000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 767397 10000000 9671 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 153709 2000000 8697 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 48119 625000 13047 80000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 385727 5000000 11753 80000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 772849 10000000 10567 80000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 96763 1250000 9513 80000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(368607, 5000000, 571, 5625000),
   (369089, 5000000, 1027, 11250000),
   (739319, 10000000, 6161, 45000000),
   (37031, 500000, 1387, 11250000),
   (741791, 10000000, 4991, 45000000),
   (148569, 2000000, 899, 9000000),
   (744093, 10000000, 6737, 45000000),
   (149103, 2000000, 6061, 45000000),
   (149359, 2000000, 5459, 45000000),
   (747947, 10000000, 4909, 45000000),
   (748983, 10000000, 883, 9000000),
   (75021, 1000000, 1657, 11250000),
   (751609, 10000000, 5963, 45000000),
   (188217, 2500000, 671, 5625000),
   (754001, 10000000, 4829, 45000000),
   (754613, 10000000, 3993, 80000000),
   (755237, 10000000, 5991, 80000000),
   (756173, 10000000, 1797, 16000000),
   (18931, 250000, 8087, 80000000),
   (94813, 1250000, 12137, 80000000),
   (151989, 2000000, 10919, 80000000),
   (380621, 5000000, 9833, 80000000),
   (762409, 10000000, 8839, 80000000),
   (763459, 10000000, 7961, 80000000),
   (764703, 10000000, 11943, 80000000),
   (766121, 10000000, 2149, 16000000),
   (767397, 10000000, 9671, 80000000),
   (153709, 2000000, 8697, 80000000),
   (48119, 625000, 13047, 80000000),
   (385727, 5000000, 11753, 80000000),
   (772849, 10000000, 10567, 80000000),
   (96763, 1250000, 9513, 80000000)]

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

end SquareCover.Layer.Side.Data.S48
