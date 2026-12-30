import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S36

theorem a0 : check frOps (angleData 448373 10000000 1093 20000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 112223 2500000 983 20000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 224679 5000000 881 20000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 449777 10000000 159 4000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 225137 5000000 1193 20000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 11271 250000 1071 20000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 451349 10000000 193 4000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 451807 10000000 867 20000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 452219 10000000 781 20000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 452707 10000000 1171 20000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 453263 10000000 1053 20000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 453763 10000000 947 20000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 454213 10000000 853 20000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 227309 5000000 767 20000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 227549 5000000 1153 20000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 91129 2000000 207 4000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 456137 10000000 933 20000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 22829 500000 839 20000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 228489 5000000 753 20000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 9149 200000 227 4000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 457989 10000000 1021 20000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 229237 5000000 919 20000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 45891 1000000 33 800000) = true := by decide +kernel
theorem a23 : check frOps (angleData 229713 5000000 1239 20000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 230007 5000000 1113 20000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 460543 10000000 1003 20000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 461019 10000000 901 20000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 461447 10000000 811 20000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 230977 5000000 1217 20000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 115633 2500000 219 4000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 115763 2500000 197 4000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 2897 62500 887 20000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(448373, 10000000, 1093, 20000000),
   (112223, 2500000, 983, 20000000),
   (224679, 5000000, 881, 20000000),
   (449777, 10000000, 159, 4000000),
   (225137, 5000000, 1193, 20000000),
   (11271, 250000, 1071, 20000000),
   (451349, 10000000, 193, 4000000),
   (451807, 10000000, 867, 20000000),
   (452219, 10000000, 781, 20000000),
   (452707, 10000000, 1171, 20000000),
   (453263, 10000000, 1053, 20000000),
   (453763, 10000000, 947, 20000000),
   (454213, 10000000, 853, 20000000),
   (227309, 5000000, 767, 20000000),
   (227549, 5000000, 1153, 20000000),
   (91129, 2000000, 207, 4000000),
   (456137, 10000000, 933, 20000000),
   (22829, 500000, 839, 20000000),
   (228489, 5000000, 753, 20000000),
   (9149, 200000, 227, 4000000),
   (457989, 10000000, 1021, 20000000),
   (229237, 5000000, 919, 20000000),
   (45891, 1000000, 33, 800000),
   (229713, 5000000, 1239, 20000000),
   (230007, 5000000, 1113, 20000000),
   (460543, 10000000, 1003, 20000000),
   (461019, 10000000, 901, 20000000),
   (461447, 10000000, 811, 20000000),
   (230977, 5000000, 1217, 20000000),
   (115633, 2500000, 219, 4000000),
   (115763, 2500000, 197, 4000000),
   (2897, 62500, 887, 20000000)]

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

end SquareCover.Layer.Side.Data.S36
