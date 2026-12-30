import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S22

theorem a0 : check frOps (angleData 37911 1250000 1439 80000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 151757 5000000 2177 80000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 75943 2500000 1951 80000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 76001 2500000 1761 80000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 304213 10000000 1583 80000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 304401 10000000 57 3200000) = true := by decide +kernel
theorem a6 : check frOps (angleData 304623 10000000 2127 80000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 76219 2500000 1921 80000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 19069 625000 1727 80000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 305309 10000000 1553 80000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 305493 10000000 1391 80000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 305711 10000000 2097 80000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 7649 250000 1887 80000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 38273 1250000 1697 80000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 61277 2000000 1519 80000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 306623 10000000 2289 80000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 61379 2000000 2063 80000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 15357 500000 1857 80000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 1921 62500 1663 80000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 307557 10000000 1489 80000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 30779 1000000 2239 80000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 38507 1250000 2017 80000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 38537 1250000 1823 80000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 9641 312500 1633 80000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 154353 5000000 1471 80000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 38617 1250000 2209 80000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 154599 5000000 1983 80000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 309433 10000000 1777 80000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 309593 10000000 401 22500000) = true := by decide +kernel
theorem a29 : check frOps (angleData 309817 10000000 607 22500000) = true := by decide +kernel
theorem a30 : check frOps (angleData 310073 10000000 109 4500000) = true := by decide +kernel
theorem a31 : check frOps (angleData 310303 10000000 49 2250000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(37911, 1250000, 1439, 80000000),
   (151757, 5000000, 2177, 80000000),
   (75943, 2500000, 1951, 80000000),
   (76001, 2500000, 1761, 80000000),
   (304213, 10000000, 1583, 80000000),
   (304401, 10000000, 57, 3200000),
   (304623, 10000000, 2127, 80000000),
   (76219, 2500000, 1921, 80000000),
   (19069, 625000, 1727, 80000000),
   (305309, 10000000, 1553, 80000000),
   (305493, 10000000, 1391, 80000000),
   (305711, 10000000, 2097, 80000000),
   (7649, 250000, 1887, 80000000),
   (38273, 1250000, 1697, 80000000),
   (61277, 2000000, 1519, 80000000),
   (306623, 10000000, 2289, 80000000),
   (61379, 2000000, 2063, 80000000),
   (15357, 500000, 1857, 80000000),
   (1921, 62500, 1663, 80000000),
   (307557, 10000000, 1489, 80000000),
   (30779, 1000000, 2239, 80000000),
   (38507, 1250000, 2017, 80000000),
   (38537, 1250000, 1823, 80000000),
   (9641, 312500, 1633, 80000000),
   (154353, 5000000, 1471, 80000000),
   (38617, 1250000, 2209, 80000000),
   (154599, 5000000, 1983, 80000000),
   (309433, 10000000, 1777, 80000000),
   (309593, 10000000, 401, 22500000),
   (309817, 10000000, 607, 22500000),
   (310073, 10000000, 109, 4500000),
   (310303, 10000000, 49, 2250000)]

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

end SquareCover.Layer.Side.Data.S22
