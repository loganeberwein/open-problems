import SquareCover.Sound.Digits
import SquareCover.Aff.Check
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Lemma 6 (Section S) for the three tree readers, and Lemmas H3, H4 (Section H). All proved. -/

namespace SquareCover.Sound

theorem force_eq' {α : Type*} (n : ℕ) (f : ℕ → α) : Aff.force n f = f n := by cases n <;> rfl

/-- Closed interval test in the units of the checkers. -/
def In (c w : ℕ) (X : ℝ) : Prop := (c : ℝ) - w ≤ X ∧ X ≤ c + w

theorem In.halves {c w : ℕ} {X : ℝ} (hw : w ≤ c) (he : w % 2 = 0) (h : In c w X) :
    In (c - w / 2) (w / 2) X ∨ In (c + w / 2) (w / 2) X := by
  obtain ⟨n, rfl⟩ : ∃ n, w = 2 * n := ⟨w / 2, by omega⟩
  rw [Nat.mul_div_cancel_left _ (by norm_num)]
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  rcases le_total X c with g | g
  · left; constructor
    · rw [Nat.cast_sub (by omega)]; linarith
    · rw [Nat.cast_sub (by omega)]; linarith
  · right; constructor <;> push_cast <;> linarith

/-- **Lemma 6 for `Lines.run`.** `B` is the invariant (size limits of the boxes). -/
theorem lemma6_run (T : Lines.Tab) (Ok : ℝ → ℝ → ℝ → Prop) (Mx My Mt Ex Ey Et Bt : ℕ)
    (hbox : ∀ x y t dx dy dt : ℕ, dx ≤ x → dy ≤ y → dt ≤ t → dx ≤ Mx → dy ≤ My → dt ≤ Mt → x + dx ≤ Ex → y + dy ≤ Ey →
      t + dt ≤ Et → Bt + dt ≤ t → Lines.boxOK T x y t dx dy dt = true → ∀ X Y τ, In x dx X → In y dy Y → In t dt τ → Ok X Y τ) :
    ∀ (f x y t dx dy dt c : ℕ) (k : ℕ → Bool), dx ≤ x → dy ≤ y → dt ≤ t → dx ≤ Mx → dy ≤ My → dt ≤ Mt →
      x + dx ≤ Ex → y + dy ≤ Ey → t + dt ≤ Et → Bt + dt ≤ t → Lines.run T f x y t dx dy dt c k = true →
      (∀ X Y τ, In x dx X → In y dy Y → In t dt τ → Ok X Y τ) ∧ ∃ c', k c' = true := by
  intro f
  induction f with
  | zero => intro x y t dx dy dt c k _ _ _ _ _ _ _ _ _ _ h; simp [Lines.run] at h
  | succ f ih =>
    intro x y t dx dy dt c k h1 h2 h3 m1 m2 m3 e1 e2 e3 e4 h
    rw [Lines.run, force_eq] at h
    split at h
    · split at h
      · next hb => exact ⟨hbox x y t dx dy dt h1 h2 h3 m1 m2 m3 e1 e2 e3 e4 hb, _, h⟩
      · simp at h
    · simp only [force_eq] at h
      split at h
      · next hp =>
        have hp := Nat.eq_of_beq_eq_true hp
        obtain ⟨g1, c1, h'⟩ := ih _ _ _ _ _ _ _ _ h1 h2 (by omega) m1 m2 (by omega) e1 e2 (by omega) (by omega) h
        obtain ⟨g2, c2, h''⟩ := ih _ _ _ _ _ _ _ _ h1 h2 (by omega) m1 m2 (by omega) e1 e2 (by omega) (by omega) h'
        exact ⟨fun X Y τ a b c => (c.halves h3 hp).elim (g1 X Y τ a b) (g2 X Y τ a b), c2, h''⟩
      · simp at h
    · simp only [force_eq] at h
      split at h
      · next hp =>
        have hp := Nat.eq_of_beq_eq_true hp
        obtain ⟨g1, c1, h'⟩ := ih _ _ _ _ _ _ _ _ (by omega) h2 h3 (by omega) m2 m3 (by omega) e2 e3 e4 h
        obtain ⟨g2, c2, h''⟩ := ih _ _ _ _ _ _ _ _ (by omega) h2 h3 (by omega) m2 m3 (by omega) e2 e3 e4 h'
        exact ⟨fun X Y τ a b c => (a.halves h1 hp).elim (g1 X Y τ · b c) (g2 X Y τ · b c), c2, h''⟩
      · simp at h
    · simp only [force_eq] at h
      split at h
      · next hp =>
        have hp := Nat.eq_of_beq_eq_true hp
        obtain ⟨g1, c1, h'⟩ := ih _ _ _ _ _ _ _ _ h1 (by omega) h3 m1 (by omega) m3 e1 (by omega) e3 e4 h
        obtain ⟨g2, c2, h''⟩ := ih _ _ _ _ _ _ _ _ h1 (by omega) h3 m1 (by omega) m3 e1 (by omega) e3 e4 h'
        exact ⟨fun X Y τ a b c => (b.halves h2 hp).elim (g1 X Y τ a · c) (g2 X Y τ a · c), c2, h''⟩
      · simp at h

/-- **Lemma 6 for `Lines.run3`** (boxes given by their ends; no parity needed). -/
theorem lemma6_run3 (T : Lines.Tab) (kx ky : Bool) (Ok : ℝ → ℝ → ℝ → Prop) (Mx My Mt : ℕ)
    (hbox : ∀ xa xb ya yb ta tb : ℕ, xb ≤ Mx → yb ≤ My → tb ≤ Mt → Lines.box3OK T kx ky xa xb ya yb ta tb = true →
      ∀ X Y τ : ℝ, X ∈ Set.Icc (xa : ℝ) xb → Y ∈ Set.Icc (ya : ℝ) yb → τ ∈ Set.Icc (ta : ℝ) tb → Ok X Y τ) :
    ∀ (f xa xb ya yb ta tb c : ℕ) (k : ℕ → Bool), xa ≤ xb → ya ≤ yb → ta ≤ tb → xb ≤ Mx → yb ≤ My → tb ≤ Mt →
      Lines.run3 T kx ky f xa xb ya yb ta tb c k = true →
      (∀ X Y τ : ℝ, X ∈ Set.Icc (xa : ℝ) xb → Y ∈ Set.Icc (ya : ℝ) yb → τ ∈ Set.Icc (ta : ℝ) tb → Ok X Y τ) ∧
        ∃ c', k c' = true := by
  have cut : ∀ {a m b : ℕ} {X : ℝ}, X ∈ Set.Icc (a : ℝ) b → X ∈ Set.Icc (a : ℝ) m ∨ X ∈ Set.Icc (m : ℝ) b :=
    fun {a m b X} h => (le_total X m).elim (fun g => .inl ⟨h.1, g⟩) fun g => .inr ⟨g, h.2⟩
  intro f
  induction f with
  | zero => intro xa xb ya yb ta tb c k _ _ _ _ _ _ h; simp [Lines.run3] at h
  | succ f ih =>
    intro xa xb ya yb ta tb c k h1 h2 h3 m1 m2 m3 h
    rw [Lines.run3, force_eq] at h
    split at h
    · split at h
      · next hb => exact ⟨hbox _ _ _ _ _ _ m1 m2 m3 hb, _, h⟩
      · simp at h
    · rw [force_eq] at h
      obtain ⟨g1, c1, h'⟩ := ih _ _ _ _ _ _ _ _ h1 h2 (by omega) m1 m2 (by omega) h
      obtain ⟨g2, c2, h''⟩ := ih _ _ _ _ _ _ _ _ h1 h2 (by omega) m1 m2 m3 h'
      exact ⟨fun X Y τ a b c => (cut c).elim (g1 X Y τ a b) (g2 X Y τ a b), c2, h''⟩
    · rw [force_eq] at h
      obtain ⟨g1, c1, h'⟩ := ih _ _ _ _ _ _ _ _ (by omega) h2 h3 (by omega) m2 m3 h
      obtain ⟨g2, c2, h''⟩ := ih _ _ _ _ _ _ _ _ (by omega) h2 h3 m1 m2 m3 h'
      exact ⟨fun X Y τ a b c => (cut a).elim (g1 X Y τ · b c) (g2 X Y τ · b c), c2, h''⟩
    · rw [force_eq] at h
      obtain ⟨g1, c1, h'⟩ := ih _ _ _ _ _ _ _ _ h1 (by omega) h3 m1 (by omega) m3 h
      obtain ⟨g2, c2, h''⟩ := ih _ _ _ _ _ _ _ _ h1 (by omega) h3 m1 m2 m3 h'
      exact ⟨fun X Y τ a b c => (cut b).elim (g1 X Y τ a · c) (g2 X Y τ a · c), c2, h''⟩

/-- **Lemma 6 for `Aff.run`** (centre and half width in `x, y`; ends in `t`, always even). -/
theorem lemma6_aff (box : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (Ok : ℝ → ℝ → ℝ → Prop) (Ex Ey Et Bt Mt : ℕ)
    (hbox : ∀ x y w v ta tb : ℕ, w ≤ x → v ≤ y → ta < tb → x + w ≤ Ex → y + v ≤ Ey → tb ≤ Et → (ta + tb) % 2 = 0 → Bt ≤ ta → tb ≤ ta + Mt →
      box x y w v ta tb = true → ∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Set.Icc (ta : ℝ) tb → Ok X Y τ) :
    ∀ (f x y w v ta tb c : ℕ) (k : ℕ → Bool), w ≤ x → v ≤ y → ta < tb → x + w ≤ Ex → y + v ≤ Ey → tb ≤ Et →
      (ta + tb) % 2 = 0 → Bt ≤ ta → tb ≤ ta + Mt → Aff.run box f x y w v ta tb c k = true →
      (∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Set.Icc (ta : ℝ) tb → Ok X Y τ) ∧ ∃ c', k c' = true := by
  have cut : ∀ {a m b : ℕ} {X : ℝ}, X ∈ Set.Icc (a : ℝ) b → X ∈ Set.Icc (a : ℝ) m ∨ X ∈ Set.Icc (m : ℝ) b :=
    fun {a m b X} h => (le_total X m).elim (fun g => .inl ⟨h.1, g⟩) fun g => .inr ⟨g, h.2⟩
  have ev : ∀ {n : ℕ}, Aff.even n = true → n % 2 = 0 := fun h => Nat.eq_of_beq_eq_true h
  intro f
  induction f with
  | zero => intro x y w v ta tb c k _ _ _ _ _ _ _ _ _ h; simp [Aff.run] at h
  | succ f ih =>
    intro x y w v ta tb c k h1 h2 h3 e1 e2 e3 p b1 b2 h
    rw [Aff.run, force_eq'] at h
    split at h
    · split at h
      · next hb => exact ⟨hbox _ _ _ _ _ _ h1 h2 h3 e1 e2 e3 p b1 b2 hb, _, h⟩
      · simp at h
    · rw [force_eq'] at h
      split at h
      · next hp =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨⟨-, p1⟩, p2⟩ := hp
        have p1' := ev p1
        have p2' := ev p2
        obtain ⟨g1, c1, h'⟩ := ih _ _ _ _ _ _ _ _ h1 h2 (by omega) e1 e2 (by omega) (ev p1) b1 (by omega) h
        obtain ⟨g2, c2, h''⟩ := ih _ _ _ _ _ _ _ _ h1 h2 (by omega) e1 e2 e3 (ev p2) (by omega) (by omega) h'
        exact ⟨fun X Y τ a b c => (cut c).elim (g1 X Y τ a b) (g2 X Y τ a b), c2, h''⟩
      · simp at h
    · rw [force_eq'] at h
      split at h
      · next hp =>
        have hp := ev hp
        obtain ⟨g1, c1, h'⟩ := ih _ _ _ _ _ _ _ _ (by omega) h2 h3 (by omega) e2 e3 p b1 b2 h
        obtain ⟨g2, c2, h''⟩ := ih _ _ _ _ _ _ _ _ (by omega) h2 h3 (by omega) e2 e3 p b1 b2 h'
        exact ⟨fun X Y τ a b c => (a.halves h1 hp).elim (g1 X Y τ · b c) (g2 X Y τ · b c), c2, h''⟩
      · simp at h
    · rw [force_eq'] at h
      split at h
      · next hp =>
        have hp := ev hp
        obtain ⟨g1, c1, h'⟩ := ih _ _ _ _ _ _ _ _ h1 (by omega) h3 e1 (by omega) e3 p b1 b2 h
        obtain ⟨g2, c2, h''⟩ := ih _ _ _ _ _ _ _ _ h1 (by omega) h3 e1 (by omega) e3 p b1 b2 h'
        exact ⟨fun X Y τ a b c => (b.halves h2 hp).elim (g1 X Y τ a · c) (g2 X Y τ a · c), c2, h''⟩
      · simp at h

/-! ### H3, H4 -/

/-- **Lemma H3.** `F` is the mass of a line below a height, `hi, lo` the ends of the true chord. -/
theorem lemmaH3 {F : ℝ → ℝ} (hF : Monotone F) {hi lo Hi Lo : ℝ} (h1 : hi ≤ Hi) (h2 : Lo ≤ lo) (h3 : Lo ≤ Hi) :
    max 0 (F hi - F lo) ≤ F Hi - F Lo :=
  max_le (sub_nonneg.2 (hF h3)) (by linarith [hF h1, hF h2])

/-- **Lemma H4.** `a K = |S ∩ K|`, `ap K = |Q⁺ ∩ K|`, `am K = |Q⁻ ∩ K|`. -/
theorem lemmaH4 {ι : Type*} (s : Finset ι) (ρ a ap am : ι → ℝ) (l : ℝ) (h1 : ∑ K ∈ s, a K = 1)
    (hp : ∀ K ∈ s, a K ≤ ap K) (hm : ∀ K ∈ s, am K ≤ a K) :
    ∑ K ∈ s, ρ K * a K ≤ l + ∑ K ∈ s, max 0 (ρ K - l) * ap K - ∑ K ∈ s, max 0 (l - ρ K) * am K := by
  have e : ∑ K ∈ s, ρ K * a K = l + ∑ K ∈ s, (ρ K - l) * a K := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]; ring
  rw [e, add_sub_assoc, ← Finset.sum_sub_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun K hK => ?_)
  rcases le_total (ρ K) l with g | g
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith [hm K hK]
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith [hp K hK]

end SquareCover.Sound
