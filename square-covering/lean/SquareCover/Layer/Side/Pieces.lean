/-
  Analytic core of the side inequality: a function that is convex between break points is `≤ 0` as
  soon as it is `≤ 0` at the ends and at the break points; and the resulting vertex principle for
  `base y + Σ (Λ(y + upper t) - Λ(y + lower t))` on a strip.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace SquareCover.Layer.Side

open Set

/-- `f` is affine on `[u, v]`. -/
def AffOn (f : ℝ → ℝ) (u v : ℝ) : Prop := ∃ m k, ∀ x ∈ Icc u v, f x = m * x + k

theorem AffOn.const (c u v : ℝ) : AffOn (fun _ => c) u v := ⟨0, c, fun x _ => by ring⟩

theorem AffOn.add {f g u v} (hf : AffOn f u v) (hg : AffOn g u v) :
    AffOn (fun x => f x + g x) u v := by
  obtain ⟨m, k, h⟩ := hf
  obtain ⟨m', k', h'⟩ := hg
  exact ⟨m + m', k + k', fun x hx => by simp only [h x hx, h' x hx]; ring⟩

theorem AffOn.sub {f g u v} (hf : AffOn f u v) (hg : AffOn g u v) :
    AffOn (fun x => f x - g x) u v := by
  obtain ⟨m, k, h⟩ := hf
  obtain ⟨m', k', h'⟩ := hg
  exact ⟨m - m', k - k', fun x hx => by simp only [h x hx, h' x hx]; ring⟩

theorem AffOn.const_mul (c : ℝ) {f u v} (hf : AffOn f u v) : AffOn (fun x => c * f x) u v := by
  obtain ⟨m, k, h⟩ := hf
  exact ⟨c * m, c * k, fun x hx => by simp only [h x hx]; ring⟩

theorem AffOn.cvx {f u v} (hf : AffOn f u v) : ConvexOn ℝ (Icc u v) f := by
  obtain ⟨m, k, h⟩ := hf
  refine ⟨convex_Icc u v, fun x hx y hy a b ha hb hab => le_of_eq ?_⟩
  rw [h _ (convex_Icc u v hx hy ha hb hab), h x hx, h y hy]
  simp only [smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  ring

/-- A square of an affine function, plus a constant, is convex. -/
theorem cvx_sq {f : ℝ → ℝ} {u v α e β : ℝ} (hα : 0 ≤ α)
    (h : ∀ x ∈ Icc u v, f x = α * (x + e) ^ 2 + β) : ConvexOn ℝ (Icc u v) f := by
  refine ⟨convex_Icc u v, fun x hx y hy a b ha hb hab => ?_⟩
  rw [h _ (convex_Icc u v hx hy ha hb hab), h x hx, h y hy]
  simp only [smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  have : 0 ≤ α * (a * (1 - a)) * (x - y) ^ 2 := by
    exact mul_nonneg (mul_nonneg hα (mul_nonneg ha hb)) (sq_nonneg _)
  nlinarith

/-- **One variable.** -/
theorem le_of_pieces (f : ℝ → ℝ) (a b : ℝ) (B : List ℝ)
    (hc : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ x ∈ B, ¬ (u < x ∧ x < v)) → ConvexOn ℝ (Icc u v) f)
    (ha : f a ≤ 0) (hb : f b ≤ 0) (hB : ∀ x ∈ B, a ≤ x → x ≤ b → f x ≤ 0) :
    ∀ x ∈ Icc a b, f x ≤ 0 := by
  rintro x ⟨hax, hxb⟩
  have hab : a ≤ b := hax.trans hxb
  let S : Finset ℝ := insert a (insert b (B.toFinset.filter fun y => a ≤ y ∧ y ≤ b))
  have hS : ∀ y ∈ S, a ≤ y ∧ y ≤ b ∧ f y ≤ 0 := by
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset] at hy
    rcases hy with rfl | rfl | ⟨h1, h2, h3⟩
    · exact ⟨le_refl _, hab, ha⟩
    · exact ⟨hab, le_refl _, hb⟩
    · exact ⟨h2, h3, hB y h1 h2 h3⟩
  have hL : (S.filter (· ≤ x)).Nonempty :=
    ⟨a, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hax⟩⟩
  have hR : (S.filter (x ≤ ·)).Nonempty :=
    ⟨b, Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hxb⟩⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (S.filter (· ≤ x)).max' hL := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (S.filter (x ≤ ·)).min' hR := ⟨_, rfl⟩
  have um := Finset.mem_filter.1 (hu ▸ Finset.max'_mem _ hL)
  have vm := Finset.mem_filter.1 (hv ▸ Finset.min'_mem _ hR)
  have huv : u ≤ v := um.2.trans vm.2
  have hcv := hc u v (hS u um.1).1 huv (hS v vm.1).2.1 (by
    rintro y hy ⟨h1, h2⟩
    have yS : y ∈ S := by
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.2
        ⟨List.mem_toFinset.2 hy, ?_, ?_⟩))
      · exact (hS u um.1).1.trans h1.le
      · exact h2.le.trans (hS v vm.1).2.1
    rcases le_total y x with h | h
    · have : y ≤ u := hu ▸ Finset.le_max' _ _ (Finset.mem_filter.2 ⟨yS, h⟩)
      linarith
    · have : v ≤ y := hv ▸ Finset.min'_le _ _ (Finset.mem_filter.2 ⟨yS, h⟩)
      linarith)
  exact (ConvexOn.le_max_of_mem_Icc hcv (left_mem_Icc.2 huv) (right_mem_Icc.2 huv) ⟨um.2, vm.2⟩).trans
    (max_le (hS u um.1).2.2 (hS v vm.1).2.2)

/-- An affine function that does not cross `l` inside `(u, v)` stays on one side of it. -/
theorem no_cross {u v m k l : ℝ} (h : ∀ x ∈ Ioo u v, m * x + k = l → m = 0) :
    (∀ x ∈ Icc u v, m * x + k ≤ l) ∨ (∀ x ∈ Icc u v, l ≤ m * x + k) := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  push Not at h1 h2
  obtain ⟨p, ⟨p1, p2⟩, hp⟩ := h1
  obtain ⟨q, ⟨q1, q2⟩, hq⟩ := h2
  have hm : m ≠ 0 := by
    intro hm
    rw [hm] at hp hq
    linarith
  obtain ⟨x, hx⟩ : ∃ x, m * x + k = l := ⟨(l - k) / m, by field_simp; ring⟩
  refine hm (h x ?_ hx)
  rcases lt_or_gt_of_ne hm with hn | hn
  · have a : p < x := by nlinarith
    have b : x < q := by nlinarith
    exact ⟨by linarith, by linarith⟩
  · have a : q < x := by nlinarith
    have b : x < p := by nlinarith
    exact ⟨by linarith, by linarith⟩

/-- The part of `[l, l + 1/4]` below `z`. -/
noncomputable def cl (z l : ℝ) : ℝ := max 0 (min (z - l) (1 / 4))

/-- `10000 ∫₀^z λ`. -/
noncomputable def LamR (z : ℝ) : ℝ :=
  6756 * cl z 0 + 6438 * cl z (1 / 4) + 3662 * cl z (1 / 2) + 5000 * cl z (3 / 4) + 6816 * cl z 1

/-- The break points of `LamR`. -/
noncomputable def levels : List ℝ := [0, 1 / 4, 1 / 2, 3 / 4, 1, 5 / 4]

theorem cl_aff {u v m k l : ℝ} (h0 : ∀ x ∈ Ioo u v, m * x + k = l → m = 0)
    (h1 : ∀ x ∈ Ioo u v, m * x + k = l + 1 / 4 → m = 0) :
    AffOn (fun x => cl (m * x + k) l) u v := by
  rcases no_cross h0 with a | a
  · refine ⟨0, 0, fun x hx => ?_⟩
    have := a x hx
    have e : min (m * x + k - l) (1 / 4) ≤ 0 := (min_le_left _ _).trans (by linarith)
    simp only [cl, max_eq_left e]
    ring
  rcases no_cross h1 with b | b
  · refine ⟨m, k - l, fun x hx => ?_⟩
    have := a x hx
    have := b x hx
    simp only [cl]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · refine ⟨0, 1 / 4, fun x hx => ?_⟩
    have := b x hx
    simp only [cl]
    rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
    ring

theorem LamR_aff {u v m k : ℝ} (h : ∀ L ∈ levels, ∀ x ∈ Ioo u v, m * x + k = L → m = 0) :
    AffOn (fun x => LamR (m * x + k)) u v := by
  have key : ∀ l l' : ℝ, l ∈ levels → l' ∈ levels → l' = l + 1 / 4 →
      AffOn (fun x => cl (m * x + k) l) u v := by
    intro l l' hl hl' e
    exact cl_aff (h l hl) (e ▸ h l' hl')
  have m0 : (0 : ℝ) ∈ levels := by simp [levels]
  have m1 : (1 / 4 : ℝ) ∈ levels := by simp [levels]
  have m2 : (1 / 2 : ℝ) ∈ levels := by simp [levels]
  have m3 : (3 / 4 : ℝ) ∈ levels := by simp [levels]
  have m4 : (1 : ℝ) ∈ levels := by simp [levels]
  have m5 : (5 / 4 : ℝ) ∈ levels := by simp [levels]
  unfold LamR
  exact ((((((key _ _ m0 m1 (by norm_num)).const_mul 6756).add
    ((key _ _ m1 m2 (by norm_num)).const_mul 6438)).add
    ((key _ _ m2 m3 (by norm_num)).const_mul 3662)).add
    ((key _ _ m3 m4 (by norm_num)).const_mul 5000)).add
    ((key _ _ m4 m5 (by norm_num)).const_mul 6816))

/-! ### The vertex principle on one strip -/

/-- A vertical line in a strip: its chord is `[y + lA + lB t, y + uA + uB t]`. -/
structure Chord where
  uA : ℝ
  uB : ℝ
  lA : ℝ
  lB : ℝ

noncomputable def total (base : ℝ → ℝ) (E : List Chord) (t y : ℝ) : ℝ :=
  base y + (E.map fun e => LamR (y + e.uA + e.uB * t) - LamR (y + e.lA + e.lB * t)).sum

/-- The sloped break lines `y = f.1 + f.2 t`. -/
noncomputable def linesOf (E : List Chord) : List (ℝ × ℝ) :=
  E.flatMap fun e => levels.map (fun L => (L - e.uA, -e.uB)) ++ levels.map (fun L => (L - e.lA, -e.lB))

theorem sum_aff {α : Type} (l : List α) (f : α → ℝ → ℝ) (u v : ℝ)
    (h : ∀ a ∈ l, AffOn (f a) u v) : AffOn (fun x => (l.map fun a => f a x).sum) u v := by
  induction l with
  | nil => simpa using AffOn.const 0 u v
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem mem_linesOf {E : List Chord} {e : Chord} (he : e ∈ E) {L : ℝ} (hL : L ∈ levels) :
    (L - e.uA, -e.uB) ∈ linesOf E ∧ (L - e.lA, -e.lB) ∈ linesOf E := by
  constructor <;> refine List.mem_flatMap.2 ⟨e, he, List.mem_append.2 ?_⟩
  · exact Or.inl (List.mem_map.2 ⟨L, hL, rfl⟩)
  · exact Or.inr (List.mem_map.2 ⟨L, hL, rfl⟩)

/-- **Two variables.** -/
theorem strip_principle (base : ℝ → ℝ) (E : List Chord) (Hl : List ℝ) (ymin ymax ta tb : ℝ)
    (hbe : ∀ f ∈ linesOf E, f.2 ≠ 0)
    (hbase : ∀ u v, ymin ≤ u → u ≤ v → v ≤ ymax → (∀ x ∈ Hl, ¬ (u < x ∧ x < v)) →
      ConvexOn ℝ (Icc u v) base)
    (hmin : ymin ∈ Hl) (hmax : ymax ∈ Hl)
    (VA : ∀ t, t = ta ∨ t = tb → ∀ y ∈ Hl, ymin ≤ y → y ≤ ymax → total base E t y ≤ 0)
    (VB : ∀ t, t = ta ∨ t = tb → ∀ f ∈ linesOf E, ymin ≤ f.1 + f.2 * t → f.1 + f.2 * t ≤ ymax →
      total base E t (f.1 + f.2 * t) ≤ 0)
    (VC : ∀ f ∈ linesOf E, ∀ y ∈ Hl, ta < (y - f.1) / f.2 → (y - f.1) / f.2 < tb →
      ymin ≤ y → y ≤ ymax → total base E ((y - f.1) / f.2) y ≤ 0)
    (VD : ∀ f ∈ linesOf E, ∀ g ∈ linesOf E, f.2 ≠ g.2 → ∀ t, t = (g.1 - f.1) / (f.2 - g.2) →
      ta < t → t < tb → ymin ≤ f.1 + f.2 * t → f.1 + f.2 * t ≤ ymax →
      total base E t (f.1 + f.2 * t) ≤ 0) :
    ∀ t ∈ Icc ta tb, ∀ y ∈ Icc ymin ymax, total base E t y ≤ 0 := by
  -- along a curve `t = κ y + μ`
  have curve : ∀ (κ μ a b : ℝ), ymin ≤ a → b ≤ ymax →
      total base E (κ * a + μ) a ≤ 0 → total base E (κ * b + μ) b ≤ 0 →
      (∀ y ∈ Hl, a ≤ y → y ≤ b → total base E (κ * y + μ) y ≤ 0) →
      (∀ f ∈ linesOf E, ∀ y, a ≤ y → y ≤ b → y = f.1 + f.2 * (κ * y + μ) → 1 - f.2 * κ ≠ 0 →
        total base E (κ * y + μ) y ≤ 0) →
      ∀ y ∈ Icc a b, total base E (κ * y + μ) y ≤ 0 := by
    intro κ μ a b ha hb ea eb eH eF
    refine le_of_pieces (fun y => total base E (κ * y + μ) y) a b
      (Hl ++ ((linesOf E).filter fun f => decide (1 - f.2 * κ ≠ 0)).map
        fun f => (f.1 + f.2 * μ) / (1 - f.2 * κ)) ?_ ea eb ?_
    · intro u v hu huv hv hno
      have c1 := hbase u v (ha.trans hu) huv (hv.trans hb)
        (fun x hx => hno x (List.mem_append_left _ hx))
      have c2 : AffOn (fun y => (E.map fun e => LamR (y + e.uA + e.uB * (κ * y + μ))
          - LamR (y + e.lA + e.lB * (κ * y + μ))).sum) u v := by
        refine sum_aff E (fun e y => LamR (y + e.uA + e.uB * (κ * y + μ))
          - LamR (y + e.lA + e.lB * (κ * y + μ))) u v fun e he => ?_
        have one : ∀ A B : ℝ, (∀ L ∈ levels, (L - A, -B) ∈ linesOf E) →
            AffOn (fun y => LamR (y + A + B * (κ * y + μ))) u v := by
          intro A B hm
          have e1 : (fun y => LamR (y + A + B * (κ * y + μ)))
              = fun y => LamR ((1 + B * κ) * y + (A + B * μ)) := by
            funext y; congr 1; ring
          rw [e1]
          refine LamR_aff fun L hL x hx hxL => ?_
          by_contra h0
          have h0' : 1 - -B * κ ≠ 0 := by
            intro h; apply h0; linarith
          refine hno ((L - A + -B * μ) / (1 - -B * κ)) (List.mem_append_right _
            (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm L hL, decide_eq_true h0'⟩, rfl⟩)) ?_
          have : (L - A + -B * μ) / (1 - -B * κ) = x := by
            rw [div_eq_iff h0']; linear_combination -hxL
          rw [this]
          exact hx
        exact (one _ _ fun L hL => (mem_linesOf he hL).1).sub
          (one _ _ fun L hL => (mem_linesOf he hL).2)
      exact c1.add c2.cvx
    · intro y hy h1 h2
      rcases List.mem_append.1 hy with h | h
      · exact eH y h h1 h2
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
        obtain ⟨hf, h0⟩ := List.mem_filter.1 hf
        have h0 := of_decide_eq_true h0
        refine eF f hf _ h1 h2 ?_ h0
        field_simp
        ring
  -- the two ends in `t`, and the sloped lines
  have ends : ∀ τ, τ = ta ∨ τ = tb → ∀ y ∈ Icc ymin ymax, total base E τ y ≤ 0 := by
    intro τ hτ y hy
    have h := curve 0 τ ymin ymax le_rfl le_rfl
    simp only [zero_mul, zero_add] at h
    exact h (VA τ hτ ymin hmin le_rfl (hy.1.trans hy.2)) (VA τ hτ ymax hmax (hy.1.trans hy.2) le_rfl)
      (fun y hy h1 h2 => VA τ hτ y hy h1 h2)
      (fun f hf y h1 h2 e _ => by rw [e]; exact VB τ hτ f hf (e ▸ h1) (e ▸ h2)) y hy
  have on : ∀ f ∈ linesOf E, ∀ y ∈ Icc ymin ymax, ta ≤ (y - f.1) / f.2 → (y - f.1) / f.2 ≤ tb →
      total base E ((y - f.1) / f.2) y ≤ 0 := by
    intro f hf y hy t1 t2
    have h2 := hbe f hf
    have eqt : ∀ t, f.1 + f.2 * t = y → (y - f.1) / f.2 = t := fun t e => by
      rw [div_eq_iff h2, ← e]; ring
    have back : ∀ t, (y - f.1) / f.2 = t → f.1 + f.2 * t = y := fun t e => by
      rw [← e]; field_simp; ring
    -- the range of `y` on this line
    have mono : ∀ t, ta ≤ t → t ≤ tb →
        min (f.1 + f.2 * ta) (f.1 + f.2 * tb) ≤ f.1 + f.2 * t ∧
        f.1 + f.2 * t ≤ max (f.1 + f.2 * ta) (f.1 + f.2 * tb) := by
      intro t a b
      rcases le_total 0 f.2 with s | s
      · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
      · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩
    have inv : ∀ z, min (f.1 + f.2 * ta) (f.1 + f.2 * tb) ≤ z →
        z ≤ max (f.1 + f.2 * ta) (f.1 + f.2 * tb) → ta ≤ (z - f.1) / f.2 ∧ (z - f.1) / f.2 ≤ tb := by
      intro z a b
      have tab : ta ≤ tb := t1.trans t2
      have e : f.1 + f.2 * ((z - f.1) / f.2) = z := by field_simp; ring
      rcases lt_or_gt_of_ne h2 with s | s
      · rw [min_eq_right (by nlinarith)] at a
        rw [max_eq_left (by nlinarith)] at b
        constructor <;> nlinarith
      · rw [min_eq_left (by nlinarith)] at a
        rw [max_eq_right (by nlinarith)] at b
        constructor <;> nlinarith
    obtain ⟨p, hp⟩ : ∃ p, p = max ymin (min (f.1 + f.2 * ta) (f.1 + f.2 * tb)) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = min ymax (max (f.1 + f.2 * ta) (f.1 + f.2 * tb)) := ⟨_, rfl⟩
    have m := mono _ t1 t2
    rw [back _ rfl] at m
    have py : p ≤ y := hp ▸ max_le hy.1 m.1
    have yq : y ≤ q := hq ▸ le_min hy.2 m.2
    have pa : ymin ≤ p := hp ▸ le_max_left _ _
    have qb : q ≤ ymax := hq ▸ min_le_left _ _
    have inJ : ∀ z, p ≤ z → z ≤ q → ta ≤ (z - f.1) / f.2 ∧ (z - f.1) / f.2 ≤ tb := by
      intro z a b
      exact inv z (le_trans (le_max_right _ _) (hp ▸ a)) (le_trans (hq ▸ b) (min_le_right _ _))
    -- the form of the curve
    have form : ∀ z, (1 / f.2) * z + -f.1 / f.2 = (z - f.1) / f.2 := fun z => by ring
    -- points of the line that are break points
    have pt : ∀ z, p ≤ z → z ≤ q → (z ∈ Hl ∨ ((z - f.1) / f.2 = ta ∨ (z - f.1) / f.2 = tb) ∨
        ∃ g ∈ linesOf E, g.2 ≠ f.2 ∧ z = g.1 + g.2 * ((z - f.1) / f.2)) →
        total base E ((z - f.1) / f.2) z ≤ 0 := by
      intro z a b h
      have za : ymin ≤ z := pa.trans a
      have zb : z ≤ ymax := b.trans qb
      have ez : f.1 + f.2 * ((z - f.1) / f.2) = z := by field_simp; ring
      obtain ⟨c1, c2⟩ := inJ z a b
      by_cases hta : (z - f.1) / f.2 = ta
      · have := VB ta (Or.inl rfl) f hf
        rw [show f.1 + f.2 * ta = z by rw [← hta]; exact ez] at this
        rw [hta]; exact this za zb
      by_cases htb : (z - f.1) / f.2 = tb
      · have := VB tb (Or.inr rfl) f hf
        rw [show f.1 + f.2 * tb = z by rw [← htb]; exact ez] at this
        rw [htb]; exact this za zb
      have s1 : ta < (z - f.1) / f.2 := lt_of_le_of_ne c1 (Ne.symm hta)
      have s2 : (z - f.1) / f.2 < tb := lt_of_le_of_ne c2 htb
      rcases h with h | h | ⟨g, hg, ne, e⟩
      · exact VC f hf z h s1 s2 za zb
      · exact absurd h (not_or.2 ⟨hta, htb⟩)
      · have et : (z - f.1) / f.2 = (g.1 - f.1) / (f.2 - g.2) := by
          rw [eq_div_iff (sub_ne_zero.2 ne.symm)]
          linear_combination ez + e
        have := VD f hf g hg ne.symm _ et s1 s2
        rw [ez] at this
        exact this za zb
    have endpt : ∀ z, p ≤ z → z ≤ q → (z = ymin ∨ z = ymax ∨ z = f.1 + f.2 * ta ∨ z = f.1 + f.2 * tb) →
        total base E ((z - f.1) / f.2) z ≤ 0 := by
      intro z a b h
      refine pt z a b ?_
      rcases h with h | h | h | h
      · exact Or.inl (h ▸ hmin)
      · exact Or.inl (h ▸ hmax)
      · exact Or.inr (Or.inl (Or.inl (show (z - f.1) / f.2 = ta by rw [div_eq_iff h2, h]; ring)))
      · exact Or.inr (Or.inl (Or.inr (show (z - f.1) / f.2 = tb by rw [div_eq_iff h2, h]; ring)))
    have pq : p ≤ q := py.trans yq
    have ep : p = ymin ∨ p = ymax ∨ p = f.1 + f.2 * ta ∨ p = f.1 + f.2 * tb := by
      rcases max_choice ymin (min (f.1 + f.2 * ta) (f.1 + f.2 * tb)) with h | h
      · exact Or.inl (hp.trans h)
      rcases min_choice (f.1 + f.2 * ta) (f.1 + f.2 * tb) with h' | h'
      · exact Or.inr (Or.inr (Or.inl (hp.trans (h.trans h'))))
      · exact Or.inr (Or.inr (Or.inr (hp.trans (h.trans h'))))
    have eq' : q = ymin ∨ q = ymax ∨ q = f.1 + f.2 * ta ∨ q = f.1 + f.2 * tb := by
      rcases min_choice ymax (max (f.1 + f.2 * ta) (f.1 + f.2 * tb)) with h | h
      · exact Or.inr (Or.inl (hq.trans h))
      rcases max_choice (f.1 + f.2 * ta) (f.1 + f.2 * tb) with h' | h'
      · exact Or.inr (Or.inr (Or.inl (hq.trans (h.trans h'))))
      · exact Or.inr (Or.inr (Or.inr (hq.trans (h.trans h'))))
    have hc := curve (1 / f.2) (-f.1 / f.2) p q pa qb
    simp only [form] at hc
    refine hc (endpt p le_rfl pq ep) (endpt q pq le_rfl eq') (fun z hz a b => pt z a b (Or.inl hz))
      (fun g hg z a b e ne => pt z a b (Or.inr (Or.inr ⟨g, hg, ?_, e⟩))) y ⟨py, yq⟩
    intro h
    apply ne
    rw [h]; field_simp; ring
  -- now in `t`
  intro t ht y hy
  refine le_of_pieces (fun t => total base E t y) ta tb ((linesOf E).map fun f => (y - f.1) / f.2) ?_
    (ends ta (Or.inl rfl) y hy) (ends tb (Or.inr rfl) y hy) ?_ t ht
  · intro u v _ _ _ hno
    have c : AffOn (fun t => (E.map fun e => LamR (y + e.uA + e.uB * t)
        - LamR (y + e.lA + e.lB * t)).sum) u v := by
      refine sum_aff E (fun e t => LamR (y + e.uA + e.uB * t) - LamR (y + e.lA + e.lB * t)) u v
        fun e he => ?_
      have one : ∀ A B : ℝ, (∀ L ∈ levels, (L - A, -B) ∈ linesOf E) →
          AffOn (fun t => LamR (y + A + B * t)) u v := by
        intro A B hm
        have e1 : (fun t => LamR (y + A + B * t)) = fun t => LamR (B * t + (y + A)) := by
          funext t; congr 1; ring
        rw [e1]
        refine LamR_aff fun L hL x hx hxL => ?_
        by_contra h0
        refine hno ((y - (L - A)) / (-B)) (List.mem_map.2 ⟨_, hm L hL, rfl⟩) ?_
        have : (y - (L - A)) / (-B) = x := by
          rw [div_eq_iff (neg_ne_zero.2 h0)]; linear_combination hxL
        rw [this]
        exact hx
      exact (one _ _ fun L hL => (mem_linesOf he hL).1).sub
        (one _ _ fun L hL => (mem_linesOf he hL).2)
    exact ((AffOn.const (base y) u v).add c).cvx
  · intro x hx a b
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    exact on f hf y hy a b

end SquareCover.Layer.Side
