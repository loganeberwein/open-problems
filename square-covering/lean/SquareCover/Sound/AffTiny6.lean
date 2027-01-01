import SquareCover.Sound.AffTiny5

/-! Tiny tilts on a side, part 6: the terms, multiplied by `E = (1 + t²)(1 - t²)`, are bounded by polynomials. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- A chord inside another one. -/
theorem rm_sub {i j : ℕ} (hi : i < 12) (hj : j < 12) {l h l' h' N F m : ℝ} (h0 : 0 ≤ l') (a1 : l' ≤ l) (a2 : l ≤ h) (a3 : h ≤ h') (hl : h' - l' ≤ 1) (h1 : h' ≤ 10)
    (h9 : l' ≤ 9) (n1 : (nr i : ℝ) ≤ N) (n2 : (nr j : ℝ) ≤ N) (f1 : (fr i : ℝ) ≤ F) (f2 : (fr j : ℝ) ≤ F) (mn : (nr i : ℝ) ≤ m ∨ (nr j : ℝ) ≤ m) (mf : (fr i : ℝ) ≤ m ∨ (fr j : ℝ) ≤ m) :
    rm i l h + rm j l' h' ≤ (N + F) / 2 + m * (h - l) := by
  rw [rm_eq hi (h0.trans a1) a2 (a3.trans h1), rm_eq hj h0 (a1.trans (a2.trans a3)) h1]
  have p := Fi_add h0 h9
  obtain ⟨b1, b2⟩ := Fi_lip h0 a1 (by linarith)
  obtain ⟨c1, c2⟩ := Fi_lip (h0.trans a1) a2 (by linarith)
  obtain ⟨d1, d2⟩ := Fi_lip (l := h) (h := h') (by linarith) a3 h1
  obtain ⟨e1, e2⟩ := Fi_lip (l := h') (h := l' + 1) (by linarith) (by linarith) (by linarith)
  have gen : ∀ {a b c u v N m : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ u → 0 ≤ v → u ≤ N → v ≤ N → (u ≤ m ∨ v ≤ m) → a + b + c ≤ 1 / 2 → u * b + v * (a + b + c) ≤ N / 2 + m * b := by
    intro a b c u v N m ha hb hc hu hv g1 g2 g3 g
    have hN := hu.trans g1
    have k := mul_le_mul_of_nonneg_left g hN
    rcases g3 with g3 | g3
    · nlinarith [mul_le_mul_of_nonneg_right g3 hb, mul_le_mul_of_nonneg_right g2 (by linarith : 0 ≤ a + b + c)]
    · nlinarith [mul_le_mul_of_nonneg_right g3 hb, mul_le_mul_of_nonneg_right g2 (by linarith : 0 ≤ a + c), mul_le_mul_of_nonneg_right g1 hb]
  have A := gen (a := l - l' - (Fi l - Fi l')) (b := h - l - (Fi h - Fi l)) (c := h' - h - (Fi h' - Fi h)) (by linarith) (by linarith) (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _) n1 n2 mn (by linarith)
  have B := gen (a := Fi l - Fi l') (b := Fi h - Fi l) (c := Fi h' - Fi h) b1 c1 d1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) f1 f2 mf (by linarith)
  linarith

theorem pick4 (a b c : ℝ) : ∃ M, (M = 0 ∨ M = a ∨ M = b ∨ M = c) ∧ 0 ≤ M ∧ a ≤ M ∧ b ≤ M ∧ c ≤ M := by
  refine ⟨max (max 0 a) (max b c), ?_, (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  rcases max_choice (max 0 a) (max b c) with h | h <;> rw [h]
  · rcases max_choice 0 a with h | h <;> rw [h]
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · rcases max_choice b c with h | h <;> rw [h]
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

theorem rr_in {a : ℕ} (j : ℕ) (ha : a = j + 7) (hj : j < 12) (l h : ℝ) : rr a l h = rm j l h := by
  subst ha; unfold rr; rw [ite_eq_left (by omega), Nat.add_sub_cancel]
theorem rr_out {a : ℕ} (ha : a < 7 ∨ 19 ≤ a) (l h : ℝ) : rr a l h = 0 := ite_eq_right (by omega)

section
variable {t E : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) (hE : E = (1 + t ^ 2) * (1 - t ^ 2)) {x : ℝ} (x0 : 2 ≤ x) (x1 : x ≤ 7 / 2)
include t0 t1 hE x0 x1

/-- Full rows. -/
theorem rF {a : ℕ} (j : ℕ) (ha : a = j + 7) (hj : j < 12) {f : ℝ} (hf : |f| ≤ 1) {n g b : ℕ} (hn : nr j = n) (hg : fr j = g) (m1 : n ≤ b) (m2 : g ≤ b) :
    rr a (x + Lr t f) (x + Rr t f) * E ≤ (n + g) / 2 * E + b * (2 * t ^ 2 * (1 + t ^ 2)) := by
  rw [rr_in j ha hj]
  have T := ta_bd t0 t1
  have k := hc_eq t0 t1
  have k' := kp t0 t1
  have ft : |f * ta t| ≤ 1 / 31 := by rw [abs_mul, abs_of_pos T.1]; exact (mul_le_of_le_one_left T.1.le hf).trans T.2
  have ft := abs_le.1 ft
  refine row_full t0 t1 hE hj hn hg m1 m2 ?_ ?_ <;> (first | unfold Lr | unfold Rr)
  all_goals linarith [ft.1, ft.2, k'.1, k'.2]

variable {q : ℝ} (q0 : t ≤ q) (q1 : q ≤ 1)
include q0 q1

omit x0 x1 hE in
theorem pos_o : |off t q| ≤ 1 / 64 := by
  obtain ⟨a, b⟩ := off_bd t0 t1 q0 q1
  have := (hh_bd t0 t1).2
  rw [abs_le]; constructor <;> linarith

omit hE in
/-- Positions of the short rows. -/
theorem short_pos : (1 ≤ x + Lr t (-(1 / 2) - off t q) ∧ x + Lr t (-(1 / 2) - off t q) ≤ x - 12 / 25 ∧ x + 12 / 25 ≤ x + Rr t (1 / 2 - off t q) ∧ x + Rr t (1 / 2 - off t q) ≤ x + 13 / 25) ∧
    x - 1 / 2 - 1 / 4000 ≤ x + Lr t (-(1 / 2) - off t q) ∧
    0 ≤ (q - t) * (1 + t ^ 2) / (1 - t ^ 2) ∧ (q - t) * (1 + t ^ 2) / (1 - t ^ 2) ≤ 1 ∧ 0 ≤ (1 - q) * (1 + t ^ 2) / (1 - t ^ 2) ∧ (1 - q) * (1 + t ^ 2) / (1 - t ^ 2) ≤ 1 := by
  have T := ta_bd t0 t1
  have k := hc_eq t0 t1
  have k' := kp t0 t1
  have P := pP t0 t1
  have o := abs_le.1 (pos_o t0 t1 q0 q1)
  have ts := tsq t0 t1
  have a1 : 0 ≤ (1 / 2 + off t q) * ta t := mul_nonneg (by linarith [o.1]) T.1.le
  have a2 : (1 / 2 + off t q) * ta t ≤ 33 / 64 * (1 / 31) := mul_le_mul (by linarith [o.2]) T.2 T.1.le (by norm_num)
  have a3 : 0 ≤ (1 / 2 - off t q) * ta t := mul_nonneg (by linarith [o.2]) T.1.le
  have a4 : (1 / 2 - off t q) * ta t ≤ 33 / 64 * (1 / 31) := mul_le_mul (by linarith [o.1]) T.2 T.1.le (by norm_num)
  have e1 : Lr t (-(1 / 2) - off t q) = (1 / 2 + off t q) * ta t - hc t := by unfold Lr; ring
  have e2 : Rr t (1 / 2 - off t q) = -((1 / 2 - off t q) * ta t) + hc t := by unfold Rr; ring
  have le1 : ∀ p : ℝ, p ≤ 1 - t → p * (1 + t ^ 2) / (1 - t ^ 2) ≤ 1 := fun p hp => by
    rw [div_le_one P]; nlinarith [mul_le_mul_of_nonneg_right hp (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity), mul_pos t0 (show 0 < 1 - t by linarith)]
  rw [e1, e2]
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, div_nonneg (mul_nonneg (by linarith) (by positivity)) P.le, le1 _ (by linarith),
    div_nonneg (mul_nonneg (by linarith) (by positivity)) P.le, le1 _ (by linarith)⟩

/-- Upper short row, density bound. -/
theorem rTD {a : ℕ} (j : ℕ) (ha : a = j + 7) (hj : j < 12) {n g b : ℕ} (hn : nr j = n) (hg : fr j = g) (m1 : n ≤ b) (m2 : g ≤ b) :
    rr a (x + Tl t (1 / 2 - off t q)) (x + Rr t (1 / 2 - off t q)) * E ≤ b * ((q - t) * (1 + t ^ 2) ^ 2) := by
  rw [rr_in j ha hj]
  obtain ⟨⟨p1, p2, p3, p4⟩, _, l1, l2, l3, l4⟩ := short_pos t0 t1 x0 x1 q0 q1
  have L := len_top t0 t1 (q := q)
  have := rm_dens hj (l := x + Tl t (1 / 2 - off t q)) (h := x + Rr t (1 / 2 - off t q)) (by linarith) (by linarith) (by linarith) (b := b) (by rw [hn]; exact_mod_cast m1) (by rw [hg]; exact_mod_cast m2)
  rw [add_sub_add_left_eq_sub, L] at this
  refine (mul_le_mul_of_nonneg_right this (E_pos t0 t1 hE).le).trans (le_of_eq ?_)
  rw [mul_assoc, lenE t0 t1 hE]

/-- Upper short row, one period minus the rest. -/
theorem rTF {a : ℕ} (j : ℕ) (ha : a = j + 7) (hj : j < 12) {n g b : ℕ} (hn : nr j = n) (hg : fr j = g) (m1 : b ≤ n) (m2 : b ≤ g) :
    rr a (x + Tl t (1 / 2 - off t q)) (x + Rr t (1 / 2 - off t q)) * E ≤ (n + g) / 2 * E - b * (E - (q - t) * (1 + t ^ 2) ^ 2) := by
  rw [rr_in j ha hj]
  obtain ⟨⟨p1, p2, p3, p4⟩, _, l1, l2, l3, l4⟩ := short_pos t0 t1 x0 x1 q0 q1
  have L := len_top t0 t1 (q := q)
  have := rm_part hj (l := x + Tl t (1 / 2 - off t q)) (h := x + Rr t (1 / 2 - off t q)) (by linarith) (by linarith) (by linarith) (b := b) (by rw [hn]; exact_mod_cast m1) (by rw [hg]; exact_mod_cast m2) (by linarith) (by linarith)
  rw [add_sub_add_left_eq_sub, L, hn, hg] at this
  refine (mul_le_mul_of_nonneg_right this (E_pos t0 t1 hE).le).trans (le_of_eq ?_)
  linear_combination (b : ℝ) * lenE t0 t1 hE (q - t)

/-- Lower short row, density bound. -/
theorem rBD {a : ℕ} (j : ℕ) (ha : a = j + 7) (hj : j < 12) {n g b : ℕ} (hn : nr j = n) (hg : fr j = g) (m1 : n ≤ b) (m2 : g ≤ b) :
    rr a (x + Lr t (-(1 / 2) - off t q)) (x + Br t (-(1 / 2) - off t q)) * E ≤ b * ((1 - q) * (1 + t ^ 2) ^ 2) := by
  rw [rr_in j ha hj]
  obtain ⟨⟨p1, p2, p3, p4⟩, p5, l1, l2, l3, l4⟩ := short_pos t0 t1 x0 x1 q0 q1
  have L := len_bot t0 t1 (q := q)
  have := rm_dens hj (l := x + Lr t (-(1 / 2) - off t q)) (h := x + Br t (-(1 / 2) - off t q)) (by linarith) (by linarith) (by linarith) (b := b) (by rw [hn]; exact_mod_cast m1) (by rw [hg]; exact_mod_cast m2)
  rw [add_sub_add_left_eq_sub, L] at this
  refine (mul_le_mul_of_nonneg_right this (E_pos t0 t1 hE).le).trans (le_of_eq ?_)
  rw [mul_assoc, lenE t0 t1 hE]

/-- Lower short row, one period minus the rest. -/
theorem rBF {a : ℕ} (j : ℕ) (ha : a = j + 7) (hj : j < 12) {n g b : ℕ} (hn : nr j = n) (hg : fr j = g) (m1 : b ≤ n) (m2 : b ≤ g) :
    rr a (x + Lr t (-(1 / 2) - off t q)) (x + Br t (-(1 / 2) - off t q)) * E ≤ (n + g) / 2 * E - b * (E - (1 - q) * (1 + t ^ 2) ^ 2) := by
  rw [rr_in j ha hj]
  obtain ⟨⟨p1, p2, p3, p4⟩, p5, l1, l2, l3, l4⟩ := short_pos t0 t1 x0 x1 q0 q1
  have L := len_bot t0 t1 (q := q)
  have := rm_part hj (l := x + Lr t (-(1 / 2) - off t q)) (h := x + Br t (-(1 / 2) - off t q)) (by linarith) (by linarith) (by linarith) (b := b) (by rw [hn]; exact_mod_cast m1) (by rw [hg]; exact_mod_cast m2) (by linarith) (by linarith)
  rw [add_sub_add_left_eq_sub, L, hn, hg] at this
  refine (mul_le_mul_of_nonneg_right this (E_pos t0 t1 hE).le).trans (le_of_eq ?_)
  linear_combination (b : ℝ) * lenE t0 t1 hE (1 - q)

/-- Both short rows together. -/
theorem rUN {a a' : ℕ} (i j : ℕ) (ha : a = i + 7) (hi : i < 12) (ha' : a' = j + 7) (hj : j < 12) {n g n' g' N F m : ℕ} (hn : nr i = n) (hg : fr i = g) (hn' : nr j = n') (hg' : fr j = g')
    (n1 : n ≤ N) (n2 : n' ≤ N) (f1 : g ≤ F) (f2 : g' ≤ F) (mn : n ≤ m ∨ n' ≤ m) (mf : g ≤ m ∨ g' ≤ m) :
    (rr a (x + Lr t (-(1 / 2) - off t q)) (x + Br t (-(1 / 2) - off t q)) + rr a' (x + Tl t (1 / 2 - off t q)) (x + Rr t (1 / 2 - off t q))) * E ≤ (N + F) / 2 * E + m * (t * E) := by
  rw [rr_in i ha hi, rr_in j ha' hj]
  obtain ⟨⟨p1, p2, p3, p4⟩, p5, l1, l2, l3, l4⟩ := short_pos t0 t1 x0 x1 q0 q1
  have Lb := len_bot t0 t1 (q := q)
  have Lt := len_top t0 t1 (q := q)
  have ov := overlap t0 t1 (q := q)
  have sp := span t0 t1 (q := q)
  have sp' : 0 < 2 * t / (1 + t) := by positivity
  subst hn hg hn' hg'
  have n1 : (nr i : ℝ) ≤ N := by exact_mod_cast n1
  have n2 : (nr j : ℝ) ≤ N := by exact_mod_cast n2
  have f1 : (fr i : ℝ) ≤ F := by exact_mod_cast f1
  have f2 : (fr j : ℝ) ≤ F := by exact_mod_cast f2
  have mn : (nr i : ℝ) ≤ m ∨ (nr j : ℝ) ≤ m := by exact_mod_cast mn
  have mf : (fr i : ℝ) ≤ m ∨ (fr j : ℝ) ≤ m := by exact_mod_cast mf
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have key : rm i (x + Lr t (-(1 / 2) - off t q)) (x + Br t (-(1 / 2) - off t q)) + rm j (x + Tl t (1 / 2 - off t q)) (x + Rr t (1 / 2 - off t q)) ≤ (N + F) / 2 + m * t := by
    rcases le_total (x + Lr t (-(1 / 2) - off t q)) (x + Tl t (1 / 2 - off t q)) with c | c
    · rcases le_total (x + Br t (-(1 / 2) - off t q)) (x + Rr t (1 / 2 - off t q)) with d | d
      · refine (rm_union hi hj (by linarith) c (by linarith) d (by linarith) (by linarith) (by linarith) n1 n2 f1 f2 mn mf).trans (le_of_eq ?_)
        rw [add_sub_add_left_eq_sub, ov]
      · rw [add_comm (rm i _ _)]
        refine (rm_sub hj hi (by linarith) c (by linarith) d (by linarith) (by linarith) (by linarith) n2 n1 f2 f1 mn.symm mf.symm).trans ?_
        have := mul_le_mul_of_nonneg_left (show x + Rr t (1 / 2 - off t q) - (x + Tl t (1 / 2 - off t q)) ≤ t by linarith) m0
        linarith
    · rcases le_total (x + Br t (-(1 / 2) - off t q)) (x + Rr t (1 / 2 - off t q)) with d | d
      · refine (rm_sub hi hj (by linarith) c (by linarith) d (by linarith) (by linarith) (by linarith) n1 n2 f1 f2 mn mf).trans ?_
        have := mul_le_mul_of_nonneg_left (show x + Br t (-(1 / 2) - off t q) - (x + Lr t (-(1 / 2) - off t q)) ≤ t by linarith) m0
        linarith
      · exfalso; linarith
  refine (mul_le_mul_of_nonneg_right key (E_pos t0 t1 hE).le).trans (le_of_eq ?_)
  ring

/-- Lower short row without mass near the integer lines. -/
theorem rZO {a : ℕ} (j : ℕ) (ha : a = j + 7) (hj : j < 12) {g : ℕ} (hn : nr j = 0) (hg : fr j = g) (x2 : 9 / 4 ≤ x) (x3 : x ≤ 27 / 8) :
    let r := rr a (x + Lr t (-(1 / 2) - off t q)) (x + Br t (-(1 / 2) - off t q)) * E
    let l := x * E + t * (1 + t ^ 2) + 2 * t ^ 2 * (2 * q - 1 - t) - (1 + t ^ 2) ^ 2 / 2
    r ≤ 0 ∨ r ≤ g * (5 / 2 * E - l) ∨ r ≤ g * (l + (1 - q) * (1 + t ^ 2) ^ 2 - 3 * E) ∨ r ≤ g * ((1 - q) * (1 + t ^ 2) ^ 2 - 1 / 2 * E) := by
  intro r l
  obtain ⟨⟨p1, p2, p3, p4⟩, p5, l1, l2, l3, l4⟩ := short_pos t0 t1 x0 x1 q0 q1
  have L := len_bot t0 t1 (q := q)
  have E0 := E_pos t0 t1 hE
  have P := pP t0 t1
  obtain ⟨u, hu⟩ : ∃ u, u = x + Lr t (-(1 / 2) - off t q) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = x + Br t (-(1 / 2) - off t q) := ⟨_, rfl⟩
  have el : u * E = l := by
    rw [hu, hE]; simp only [l]; rw [hE]; unfold Lr off ta hc; field_simp; ring
  have eh : v * E = l + (1 - q) * (1 + t ^ 2) ^ 2 := by
    have := lenE t0 t1 hE (1 - q)
    rw [← L] at this; rw [← el]; rw [hu, hv]; linarith
  have uv : v - u = (1 - q) * (1 + t ^ 2) / (1 - t ^ 2) := by rw [hu, hv, ← L]; ring
  have hr : r = rm j u v * E := by simp only [r]; rw [rr_in j ha hj, ← hu, ← hv]
  rw [← hu] at p1 p2 p5
  have z : ∀ M : ℝ, 0 ≤ M → 5 / 2 - u ≤ M → v - 3 ≤ M → v - u - 1 / 2 ≤ M → r ≤ g * (M * E) := fun M m0 m1 m2 m3 => by
    have := rm_zone hj (l := u) (h := v) (by linarith) (by linarith) (by linarith) hn (by linarith) (by linarith) (by linarith) m0 m1 m2 m3
    rw [hg] at this
    rw [hr, ← mul_assoc]; exact mul_le_mul_of_nonneg_right this E0.le
  obtain ⟨M, hM, m0, m1, m2, m3⟩ := pick4 (5 / 2 - u) (v - 3) (v - u - 1 / 2)
  have k := z M m0 m1 m2 m3
  rcases hM with hM | hM | hM | hM <;> rw [hM] at k
  · exact .inl (by rwa [zero_mul, mul_zero] at k)
  · exact .inr (.inl (by rwa [sub_mul, el] at k))
  · exact .inr (.inr (.inl (by rwa [sub_mul, eh] at k)))
  · exact .inr (.inr (.inr (by rwa [sub_mul, sub_mul, el, eh, add_sub_cancel_left] at k)))
end

end SquareCover.Sound
