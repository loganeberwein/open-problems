import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S43

theorem a0 : check frOps (angleData 583687 10000000 65183 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 584547 10000000 58657 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 585321 10000000 52799 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 586017 10000000 1897 28800000) = true := by decide +kernel
theorem a4 : check frOps (angleData 586841 10000000 71231 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 587781 10000000 64129 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 588627 10000000 11539 144000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 147347 2500000 51889 720000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 73759 1250000 46607 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 295441 5000000 70033 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 295903 5000000 63023 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 592637 10000000 56641 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 118677 2000000 51071 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 297029 5000000 45841 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 118971 2000000 68927 720000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 148941 2500000 61969 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 298291 5000000 55823 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 298659 5000000 50161 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 29899 500000 45167 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 149691 2500000 67729 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 299829 5000000 61007 720000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 300231 5000000 54769 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 120237 2000000 49343 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 301021 5000000 14813 144000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 603019 10000000 66623 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 301949 5000000 59953 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 604689 10000000 53951 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 605401 10000000 48577 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 151561 2500000 14563 144000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 121441 2000000 65569 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 60807 1000000 58991 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 38053 625000 53041 720000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(583687, 10000000, 65183, 720000000),
   (584547, 10000000, 58657, 720000000),
   (585321, 10000000, 52799, 720000000),
   (586017, 10000000, 1897, 28800000),
   (586841, 10000000, 71231, 720000000),
   (587781, 10000000, 64129, 720000000),
   (588627, 10000000, 11539, 144000000),
   (147347, 2500000, 51889, 720000000),
   (73759, 1250000, 46607, 720000000),
   (295441, 5000000, 70033, 720000000),
   (295903, 5000000, 63023, 720000000),
   (592637, 10000000, 56641, 720000000),
   (118677, 2000000, 51071, 720000000),
   (297029, 5000000, 45841, 720000000),
   (118971, 2000000, 68927, 720000000),
   (148941, 2500000, 61969, 720000000),
   (298291, 5000000, 55823, 720000000),
   (298659, 5000000, 50161, 720000000),
   (29899, 500000, 45167, 720000000),
   (149691, 2500000, 67729, 720000000),
   (299829, 5000000, 61007, 720000000),
   (300231, 5000000, 54769, 720000000),
   (120237, 2000000, 49343, 720000000),
   (301021, 5000000, 14813, 144000000),
   (603019, 10000000, 66623, 720000000),
   (301949, 5000000, 59953, 720000000),
   (604689, 10000000, 53951, 720000000),
   (605401, 10000000, 48577, 720000000),
   (151561, 2500000, 14563, 144000000),
   (121441, 2000000, 65569, 720000000),
   (60807, 1000000, 58991, 720000000),
   (38053, 625000, 53041, 720000000)]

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

end SquareCover.Layer.Side.Data.S43
