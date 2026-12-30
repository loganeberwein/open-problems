import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S39

theorem a0 : check frOps (angleData 7791 156250 237 4000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 499187 10000000 1067 20000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 249847 5000000 961 20000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 250147 5000000 1439 20000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 250489 5000000 1297 20000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 250797 5000000 1167 20000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 125537 2500000 1049 20000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 251323 5000000 943 20000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 125809 2500000 1417 20000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 503909 10000000 51 800000) = true := by decide +kernel
theorem a10 : check frOps (angleData 252257 5000000 229 4000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 252529 5000000 1031 20000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 126387 2500000 929 20000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 31633 625000 1391 20000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 506789 10000000 1253 20000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 63423 1250000 1127 20000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 507919 10000000 1013 20000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 508553 10000000 1523 20000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 127319 2500000 1369 20000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 254963 5000000 1231 20000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 510511 10000000 1109 20000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 255519 5000000 999 20000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 255831 5000000 1497 20000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 512373 10000000 1347 20000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 513013 10000000 1213 20000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 513589 10000000 1091 20000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 514107 10000000 981 20000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 3217 62500 1471 20000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 515419 10000000 53 800000) = true := by decide +kernel
theorem a29 : check frOps (angleData 32253 625000 1191 20000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 258307 5000000 1073 20000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 517123 10000000 963 20000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(7791, 156250, 237, 4000000),
   (499187, 10000000, 1067, 20000000),
   (249847, 5000000, 961, 20000000),
   (250147, 5000000, 1439, 20000000),
   (250489, 5000000, 1297, 20000000),
   (250797, 5000000, 1167, 20000000),
   (125537, 2500000, 1049, 20000000),
   (251323, 5000000, 943, 20000000),
   (125809, 2500000, 1417, 20000000),
   (503909, 10000000, 51, 800000),
   (252257, 5000000, 229, 4000000),
   (252529, 5000000, 1031, 20000000),
   (126387, 2500000, 929, 20000000),
   (31633, 625000, 1391, 20000000),
   (506789, 10000000, 1253, 20000000),
   (63423, 1250000, 1127, 20000000),
   (507919, 10000000, 1013, 20000000),
   (508553, 10000000, 1523, 20000000),
   (127319, 2500000, 1369, 20000000),
   (254963, 5000000, 1231, 20000000),
   (510511, 10000000, 1109, 20000000),
   (255519, 5000000, 999, 20000000),
   (255831, 5000000, 1497, 20000000),
   (512373, 10000000, 1347, 20000000),
   (513013, 10000000, 1213, 20000000),
   (513589, 10000000, 1091, 20000000),
   (514107, 10000000, 981, 20000000),
   (3217, 62500, 1471, 20000000),
   (515419, 10000000, 53, 800000),
   (32253, 625000, 1191, 20000000),
   (258307, 5000000, 1073, 20000000),
   (517123, 10000000, 963, 20000000)]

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

end SquareCover.Layer.Side.Data.S39
