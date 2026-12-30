import SquareCover.Layer.Side.Check

namespace SquareCover.Layer.Side.Data.S56

theorem a0 : check frOps (angleData 74297 625000 843 5000000) = true := by decide +kernel
theorem a1 : check frOps (angleData 59543 500000 253 1000000) = true := by decide +kernel
theorem a2 : check frOps (angleData 1194023 10000000 949 2500000) = true := by decide +kernel
theorem a3 : check frOps (angleData 74923 625000 2847 5000000) = true := by decide +kernel
theorem a4 : check frOps (angleData 241177 2000000 427 500000) = true := by decide +kernel
theorem a5 : check frOps (angleData 606999 5000000 3843 5000000) = true := by decide +kernel
theorem a6 : check frOps (angleData 611803 5000000 1153 1000000) = true := by decide +kernel
theorem a7 : check frOps (angleData 1234559 10000000 1297 1250000) = true := by decide +kernel
theorem a8 : check frOps (angleData 124753 1000000 7783 5000000) = true := by decide +kernel
theorem a9 : check frOps (angleData 1262317 10000000 1751 1250000) = true := by decide +kernel
theorem a10 : check frOps (angleData 2041 16000 197 156250) = true := by decide +kernel
theorem a11 : check frOps (angleData 258277 2000000 591 312500) = true := by decide +kernel
theorem a12 : check frOps (angleData 1309351 10000000 851 500000) = true := by decide +kernel
theorem a13 : check frOps (angleData 16569 125000 7659 5000000) = true := by decide +kernel
theorem a14 : check frOps (angleData 336167 2500000 11489 5000000) = true := by decide +kernel
theorem a15 : check frOps (angleData 1366497 10000000 517 250000) = true := by decide +kernel
theorem a16 : check frOps (angleData 339221 2500000 35881 720000000) = true := by decide +kernel
theorem a17 : check frOps (angleData 339377 2500000 2159 28800000) = true := by decide +kernel
theorem a18 : check frOps (angleData 271689 2000000 80953 720000000) = true := by decide +kernel
theorem a19 : check frOps (angleData 27197 200000 121367 720000000) = true := by decide +kernel
theorem a20 : check frOps (angleData 680979 5000000 36437 144000000) = true := by decide +kernel
theorem a21 : check frOps (angleData 1365121 10000000 273287 720000000) = true := by decide +kernel
theorem a22 : check frOps (angleData 684933 5000000 409993 720000000) = true := by decide +kernel
theorem a23 : check frOps (angleData 172123 1250000 614999 720000000) = true := by decide +kernel
theorem a24 : check frOps (angleData 1387661 10000000 922489 720000000) = true := by decide +kernel
theorem a25 : check frOps (angleData 350919 2500000 1383671 720000000) = true := by decide +kernel
theorem a26 : check frOps (angleData 713849 5000000 2075497 720000000) = true := by decide +kernel
theorem a27 : check frOps (angleData 1455083 10000000 1867943 720000000) = true := by decide +kernel
theorem a28 : check frOps (angleData 147973 1000000 67249 28800000) = true := by decide +kernel
theorem a29 : check frOps (angleData 754459 5000000 2521847 720000000) = true := by decide +kernel
theorem a30 : check frOps (angleData 96387 625000 2269609 720000000) = true := by decide +kernel
theorem a31 : check frOps (angleData 192709 1250000 8977 180000000) = true := by decide +kernel

def L : List (Nat × Nat × Nat × Nat) :=
  [(74297, 625000, 843, 5000000),
   (59543, 500000, 253, 1000000),
   (1194023, 10000000, 949, 2500000),
   (74923, 625000, 2847, 5000000),
   (241177, 2000000, 427, 500000),
   (606999, 5000000, 3843, 5000000),
   (611803, 5000000, 1153, 1000000),
   (1234559, 10000000, 1297, 1250000),
   (124753, 1000000, 7783, 5000000),
   (1262317, 10000000, 1751, 1250000),
   (2041, 16000, 197, 156250),
   (258277, 2000000, 591, 312500),
   (1309351, 10000000, 851, 500000),
   (16569, 125000, 7659, 5000000),
   (336167, 2500000, 11489, 5000000),
   (1366497, 10000000, 517, 250000),
   (339221, 2500000, 35881, 720000000),
   (339377, 2500000, 2159, 28800000),
   (271689, 2000000, 80953, 720000000),
   (27197, 200000, 121367, 720000000),
   (680979, 5000000, 36437, 144000000),
   (1365121, 10000000, 273287, 720000000),
   (684933, 5000000, 409993, 720000000),
   (172123, 1250000, 614999, 720000000),
   (1387661, 10000000, 922489, 720000000),
   (350919, 2500000, 1383671, 720000000),
   (713849, 5000000, 2075497, 720000000),
   (1455083, 10000000, 1867943, 720000000),
   (147973, 1000000, 67249, 28800000),
   (754459, 5000000, 2521847, 720000000),
   (96387, 625000, 2269609, 720000000),
   (192709, 1250000, 8977, 180000000)]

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

end SquareCover.Layer.Side.Data.S56
