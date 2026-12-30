import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S55

theorem a0 : check frOps (angleData 110053 1000000 5951 28800000) = true := by decide +kernel
theorem a1 : check frOps (angleData 275623 2500000 133753 720000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 220963 2000000 200759 720000000) = true := by decide +kernel
theorem a3 : check frOps (angleData 138433 1250000 180697 720000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 138731 1250000 162599 720000000) = true := by decide +kernel
theorem a5 : check frOps (angleData 1111993 10000000 146281 720000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 1113923 10000000 131639 720000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 1116209 10000000 39509 144000000) = true := by decide +kernel
theorem a8 : check frOps (angleData 223763 2000000 177719 720000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 28029 250000 159961 720000000) = true := by decide +kernel
theorem a10 : check frOps (angleData 1123271 10000000 144023 720000000) = true := by decide +kernel
theorem a11 : check frOps (angleData 1125171 10000000 129577 720000000) = true := by decide +kernel
theorem a12 : check frOps (angleData 1127421 10000000 194423 720000000) = true := by decide +kernel
theorem a13 : check frOps (angleData 564993 5000000 174937 720000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 566147 5000000 31483 144000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 1134371 10000000 141673 720000000) = true := by decide +kernel
theorem a16 : check frOps (angleData 1136831 10000000 212567 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 227927 2000000 191209 720000000) = true := by decide +kernel
theorem a18 : check frOps (angleData 571079 5000000 172103 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 572573 5000000 258169 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 143569 1250000 46459 144000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 1151617 10000000 41813 144000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 1155247 10000000 62731 144000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 579693 5000000 282361 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 9096 78125 423527 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 292469 2500000 76229 144000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 234981 2000000 343031 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 59043 500000 514489 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 18557 156250 462983 720000000) = true := by decide +kernel
theorem a29 : check frOps (angleData 237157 2000000 1 20000) = true := by decide +kernel
theorem a30 : check frOps (angleData 118641 1000000 3 40000) = true := by decide +kernel
theorem a31 : check frOps (angleData 1187347 10000000 281 2500000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(110053, 1000000, 5951, 28800000),
   (275623, 2500000, 133753, 720000000),
   (220963, 2000000, 200759, 720000000),
   (138433, 1250000, 180697, 720000000),
   (138731, 1250000, 162599, 720000000),
   (1111993, 10000000, 146281, 720000000),
   (1113923, 10000000, 131639, 720000000),
   (1116209, 10000000, 39509, 144000000),
   (223763, 2000000, 177719, 720000000),
   (28029, 250000, 159961, 720000000),
   (1123271, 10000000, 144023, 720000000),
   (1125171, 10000000, 129577, 720000000),
   (1127421, 10000000, 194423, 720000000),
   (564993, 5000000, 174937, 720000000),
   (566147, 5000000, 31483, 144000000),
   (1134371, 10000000, 141673, 720000000),
   (1136831, 10000000, 212567, 720000000),
   (227927, 2000000, 191209, 720000000),
   (571079, 5000000, 172103, 720000000),
   (572573, 5000000, 258169, 720000000),
   (143569, 1250000, 46459, 144000000),
   (1151617, 10000000, 41813, 144000000),
   (1155247, 10000000, 62731, 144000000),
   (579693, 5000000, 282361, 720000000),
   (9096, 78125, 423527, 720000000),
   (292469, 2500000, 76229, 144000000),
   (234981, 2000000, 343031, 720000000),
   (59043, 500000, 514489, 720000000),
   (18557, 156250, 462983, 720000000),
   (237157, 2000000, 1, 20000),
   (118641, 1000000, 3, 40000),
   (1187347, 10000000, 281, 2500000)]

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

end SquareCover.Layer.Side.Data.S55
