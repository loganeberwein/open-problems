import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S59

theorem a0 : check frOps (angleData 2394817 10000000 803951 720000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 96351 400000 1206001 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 151543 625000 1085471 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 2417703 10000000 997 20000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 2418327 10000000 1499 20000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 37801 156250 2249 20000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 2420669 10000000 3371 20000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 2422777 10000000 5061 20000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 121297 500000 7591 20000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 486137 2000000 11389 20000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 2437803 10000000 17083 20000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 15303 62500 41 32000) = true := by decide +kernel
theorem a12 : check frOps (angleData 2460651 10000000 23059 20000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 617901 2500000 20753 20000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 1240731 5000000 18679 20000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 1245167 5000000 16809 20000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 1249159 5000000 15127 20000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 2507773 10000000 22693 20000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 314819 1250000 20423 20000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 2528253 10000000 18381 20000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 317123 1250000 16543 20000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 1272421 5000000 14889 20000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 1275957 5000000 13399 20000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 1279139 5000000 12057 20000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 512801 2000000 10851 20000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 2570787 10000000 16277 20000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 2578519 10000000 14651 20000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 1292739 5000000 2637 4000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 2591741 10000000 11867 20000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 1298689 5000000 10681 20000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 2602451 10000000 9611 20000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 325877 1250000 8649 20000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(2394817, 10000000, 803951, 720000000),
   (96351, 400000, 1206001, 720000000),
   (151543, 625000, 1085471, 720000000),
   (2417703, 10000000, 997, 20000000),
   (2418327, 10000000, 1499, 20000000),
   (37801, 156250, 2249, 20000000),
   (2420669, 10000000, 3371, 20000000),
   (2422777, 10000000, 5061, 20000000),
   (121297, 500000, 7591, 20000000),
   (486137, 2000000, 11389, 20000000),
   (2437803, 10000000, 17083, 20000000),
   (15303, 62500, 41, 32000),
   (2460651, 10000000, 23059, 20000000),
   (617901, 2500000, 20753, 20000000),
   (1240731, 5000000, 18679, 20000000),
   (1245167, 5000000, 16809, 20000000),
   (1249159, 5000000, 15127, 20000000),
   (2507773, 10000000, 22693, 20000000),
   (314819, 1250000, 20423, 20000000),
   (2528253, 10000000, 18381, 20000000),
   (317123, 1250000, 16543, 20000000),
   (1272421, 5000000, 14889, 20000000),
   (1275957, 5000000, 13399, 20000000),
   (1279139, 5000000, 12057, 20000000),
   (512801, 2000000, 10851, 20000000),
   (2570787, 10000000, 16277, 20000000),
   (2578519, 10000000, 14651, 20000000),
   (1292739, 5000000, 2637, 4000000),
   (2591741, 10000000, 11867, 20000000),
   (1298689, 5000000, 10681, 20000000),
   (2602451, 10000000, 9611, 20000000),
   (325877, 1250000, 8649, 20000000)]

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

end SquareCover.Layer.Side.Data.S59
