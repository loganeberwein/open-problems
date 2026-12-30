/-
  The quantities of the side inequality as real functions, and the statement that non-positivity at
  the finitely many vertices gives `lines ≤ area below 3/2` for every position of the square.
-/
import SquareCover.Layer.Side.Pieces

namespace SquareCover.Layer.Side

open Set

/-- One angle: `0 < s ≤ c`, lines are met by the square of side `a`, the area is that of the square of
side `sig`. -/
structure Sq where
  c : ℝ
  s : ℝ
  a : ℝ
  sig : ℝ
  ntan : ℕ

namespace Sq

variable (g : Sq)

noncomputable def T : ℝ := g.s * g.a + g.c * g.a
noncomputable def tp : ℝ := g.c * g.a - g.s * g.a
noncomputable def off : ℝ := (g.a - g.sig) * (g.c + g.s) * (1 / 2)
noncomputable def sc : ℝ := g.s * g.c
noncomputable def ss : ℝ := g.s * g.sig
noncomputable def scn : ℝ := g.c * g.sig
noncomputable def Ts : ℝ := g.ss + g.scn

/-- Lower and upper end of the chord at offset `t` from the lowest vertex. -/
noncomputable def lo (t : ℝ) : ℝ := if t ≤ 0 then -(g.c / g.s) * t else g.s / g.c * t
noncomputable def hi (t : ℝ) : ℝ :=
  if t ≤ g.tp then g.T + (t - g.tp) * (g.s / g.c) else g.T + (t - g.tp) * (-(g.c / g.s))

/-- Length of the horizontal chord at height `z` above the lowest vertex. -/
noncomputable def wid (z : ℝ) : ℝ := max 0 (min (min (z / g.sc) (g.a / g.c)) ((g.T - z) / g.sc))

noncomputable def z0 : ℝ := 1 / 4 - g.off
noncomputable def tang : List ℝ :=
  if g.ss ≤ g.z0 then []
  else (List.range (g.ntan + 1)).map fun i : ℕ => g.z0 + (g.ss - g.z0) * ((i : ℝ) / g.ntan)
noncomputable def tb : List ℝ := List.zipWith (fun a b => (a + b) * (1 / 2)) g.tang g.tang.tail
noncomputable def tline (zk z : ℝ) : ℝ := zk * zk / (2 * g.sc) - zk * z / g.sc
noncomputable def tmin (z : ℝ) : ℝ :=
  match g.tang.map fun zk => g.tline zk z with
  | [] => -(z * z / (2 * g.sc))
  | b :: l => l.foldl min b

/-- Upper bound of `-10000 ×` (area of the inner square below height `z` above its lowest vertex). -/
noncomputable def aneg (z : ℝ) : ℝ :=
  if z ≤ 0 then 0
  else if g.Ts ≤ z then -(10000 * g.sig ^ 2)
  else if z ≤ g.ss then 10000 * g.tmin z
  else if z ≤ g.scn then -(10000 * (g.ss ^ 2 / (2 * g.sc) + (z - g.ss) * g.sig / g.c))
  else 10000 * ((g.Ts - z) ^ 2 / (2 * g.sc) - g.sig ^ 2)

/-- The area of the inner square below height `z` above its lowest vertex. -/
noncomputable def area (z : ℝ) : ℝ :=
  if z ≤ 0 then 0
  else if g.Ts ≤ z then g.sig ^ 2
  else if z ≤ g.ss then z ^ 2 / (2 * g.sc)
  else if z ≤ g.scn then g.ss ^ 2 / (2 * g.sc) + (z - g.ss) * g.sig / g.c
  else g.sig ^ 2 - (g.Ts - z) ^ 2 / (2 * g.sc)

/-- Mass of the vertical line at offset `t`, the lowest vertex at height `y`. -/
noncomputable def vline (t y : ℝ) : ℝ := LamR (y + g.hi t) - LamR (y + g.lo t)

/-- Mass of the horizontal lines. -/
noncomputable def hmass (y : ℝ) : ℝ :=
  4188 * g.wid (0 - y) + 348 * g.wid (3 / 4 - y) + 2068 * g.wid (1 - y) + 1228 * g.wid (5 / 4 - y)

/-- All line mass, `two` telling whether the line at offset `t + 1` also counts. -/
noncomputable def lines (two : Bool) (t y : ℝ) : ℝ :=
  g.vline t y + (if two then g.vline (t + 1) y else 0) + g.hmass y

noncomputable def base (y : ℝ) : ℝ := g.aneg (3 / 2 - g.off - y) + g.hmass y

noncomputable def G (two : Bool) (t y : ℝ) : ℝ :=
  g.base y + (g.vline t y + if two then g.vline (t + 1) y else 0)

/-! ### Break lines -/

noncomputable def chordAt (mid sh : ℝ) : Chord :=
  let m := mid + sh
  let bu := if m ≤ g.tp then g.s / g.c else -(g.c / g.s)
  let bl := if m ≤ 0 then -(g.c / g.s) else g.s / g.c
  ⟨g.hi m - bu * mid, bu, g.lo m - bl * mid, bl⟩

noncomputable def chords (two : Bool) (mid : ℝ) : List Chord :=
  if two then [g.chordAt mid 0, g.chordAt mid 1] else [g.chordAt mid 0]

noncomputable def horFull : List ℝ :=
  [(0 : ℝ), 3 / 4, 1, 5 / 4].flatMap
      (fun h => [h - 0, h - g.s * g.a, h - g.c * g.a, h - g.T])
    ++ [g.ss, g.scn, g.Ts].map (fun e => 3 / 2 - g.off - e)
    ++ g.tb.map (fun z => 3 / 2 - g.off - z)
    ++ [-g.T, 5 / 4]

noncomputable def hor : List ℝ := g.horFull.filter fun y => decide (-g.T ≤ y ∧ y ≤ 5 / 4)

/-- The vertex conditions of the strip `[ta, tb]`. -/
structure StripOK (two : Bool) (ta tb : ℝ) : Prop where
  VA : ∀ t, t = ta ∨ t = tb → ∀ y ∈ g.hor, g.G two t y ≤ 0
  VB : ∀ t, t = ta ∨ t = tb → ∀ f ∈ linesOf (g.chords two ((ta + tb) * (1 / 2))),
    -g.T ≤ f.1 + f.2 * t → f.1 + f.2 * t ≤ 5 / 4 → g.G two t (f.1 + f.2 * t) ≤ 0
  VC : ∀ f ∈ linesOf (g.chords two ((ta + tb) * (1 / 2))), ∀ y ∈ g.hor,
    ta < (y - f.1) / f.2 → (y - f.1) / f.2 < tb → g.G two ((y - f.1) / f.2) y ≤ 0
  VD : ∀ f ∈ linesOf (g.chords two ((ta + tb) * (1 / 2))),
    ∀ f' ∈ linesOf (g.chords two ((ta + tb) * (1 / 2))), f.2 ≠ f'.2 →
    ∀ t, t = (f'.1 - f.1) / (f.2 - f'.2) → ta < t → t < tb →
    -g.T ≤ f.1 + f.2 * t → f.1 + f.2 * t ≤ 5 / 4 → g.G two t (f.1 + f.2 * t) ≤ 0

/-- What is needed of the angle. -/
structure Good : Prop where
  s0 : 0 < g.s
  sc_le : g.s ≤ g.c
  unit : g.c ^ 2 + g.s ^ 2 = 1
  sig0 : 0 < g.sig
  sig1 : g.sig ≤ 1
  a1 : 1 ≤ g.a
  ntan : 1 ≤ g.ntan
  off4 : g.off < 1 / 4
  cut1 : g.c * g.a - 1 ≤ 0
  cut2 : g.tp ≤ 1 - g.s * g.a

variable {g}

namespace Good

variable (h : g.Good)
include h

theorem c0 : 0 < g.c := lt_of_lt_of_le h.s0 h.sc_le
theorem a0 : 0 < g.a := lt_of_lt_of_le one_pos h.a1
theorem sc0 : 0 < g.sc := mul_pos h.s0 h.c0
theorem ss0 : 0 < g.ss := mul_pos h.s0 h.sig0
theorem ss_le : g.ss ≤ g.scn := mul_le_mul_of_nonneg_right h.sc_le h.sig0.le
theorem tp0 : 0 ≤ g.tp := by
  have := mul_le_mul_of_nonneg_right h.sc_le h.a0.le
  unfold tp; linarith
theorem csum : 1 < g.c + g.s := by
  have := h.unit
  have := mul_pos h.s0 h.c0
  have := h.s0
  have := h.c0
  nlinarith

/-! ### `aneg` -/

theorem z0_pos : 0 < g.z0 := by
  have := h.off4
  unfold z0; linarith

theorem tline_ge (zk z : ℝ) : -(z * z / (2 * g.sc)) ≤ g.tline zk z := by
  have s := h.sc0
  have e : g.tline zk z + z * z / (2 * g.sc) = (zk - z) ^ 2 / (2 * g.sc) := by
    unfold tline; field_simp; ring
  have : 0 ≤ (zk - z) ^ 2 / (2 * g.sc) := by positivity
  linarith

omit h in
theorem foldl_min_spec (l : List ℝ) (b : ℝ) :
    l.foldl min b ∈ b :: l ∧ ∀ x ∈ b :: l, l.foldl min b ≤ x := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    obtain ⟨m, le⟩ := ih (min b a)
    refine ⟨?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 m with e | e
      · rw [List.foldl_cons, e]
        rcases min_choice b a with e' | e' <;> rw [e'] <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    · have h0 := le (min b a) (by simp)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h0.trans (min_le_left _ _)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h0.trans (min_le_right _ _)
      · exact le x (List.mem_cons_of_mem _ hx)

theorem tmin_ge (z : ℝ) : -(z * z / (2 * g.sc)) ≤ g.tmin z := by
  unfold tmin
  split
  · exact le_rfl
  · rename_i b l e
    have m := (foldl_min_spec l b).1
    rw [← e] at m
    obtain ⟨zk, _, hk⟩ := List.mem_map.1 m
    rw [← hk]
    exact h.tline_ge zk z

/-- The minimum is attained by `k` once `k` is at least as good as every node. -/
theorem tmin_eq {z zk : ℝ} (hk : zk ∈ g.tang) (hm : ∀ y ∈ g.tang, g.tline zk z ≤ g.tline y z) :
    g.tmin z = g.tline zk z := by
  unfold tmin
  split
  · rename_i e
    rw [List.map_eq_nil_iff] at e
    rw [e] at hk
    exact absurd hk (List.not_mem_nil)
  · rename_i b l e
    obtain ⟨m, le⟩ := foldl_min_spec l b
    refine le_antisymm (le _ ?_) ?_
    · rw [← e]; exact List.mem_map.2 ⟨zk, hk, rfl⟩
    · rw [← e] at m
      obtain ⟨y, hy, hyv⟩ := List.mem_map.1 m
      rw [← hyv]
      exact hm y hy

/-- At the last node the tangent minimum is exact. -/
theorem tmin_ss : g.tmin g.ss = -(g.ss * g.ss / (2 * g.sc)) := by
  by_cases e : g.ss ≤ g.z0
  · simp [tmin, tang, if_pos e]
  have mem : g.ss ∈ g.tang := by
    rw [tang, if_neg e]
    refine List.mem_map.2 ⟨g.ntan, List.mem_range.2 (Nat.lt_succ_self _), ?_⟩
    have : (g.ntan : ℝ) ≠ 0 := by
      have := h.ntan
      positivity
    rw [div_self this]; ring
  have v : g.tline g.ss g.ss = -(g.ss * g.ss / (2 * g.sc)) := by
    have := h.sc0.ne'
    unfold tline; field_simp; ring
  rw [h.tmin_eq mem fun y _ => ?_, v]
  rw [v]
  exact h.tline_ge y _

/-- Between break points the tangent minimum is affine. -/
theorem tmin_aff {u v : ℝ} (huv : u < v) (hv : v ≤ g.ss) (hu : g.z0 ≤ u)
    (hb : ∀ b ∈ g.tb, ¬ (u < b ∧ b < v)) : AffOn g.tmin u v := by
  have e : ¬ g.ss ≤ g.z0 := by
    intro e
    exact absurd (lt_of_lt_of_le huv (hv.trans e)) (not_lt.2 hu)
  obtain ⟨n, hn⟩ : ∃ n, n = g.ntan := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ h.ntan
  have npos : (0 : ℝ) < n := by exact_mod_cast n1
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (g.ss - g.z0) / n := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ div_pos (by linarith [not_le.1 e]) npos
  have tang_eq : g.tang = (List.range (n + 1)).map fun i : ℕ => g.z0 + d * (i : ℝ) := by
    rw [tang, if_neg e, ← hn]
    refine List.map_congr_left fun i _ => ?_
    rw [hd]; ring
  -- the break points
  have tbmem : ∀ i, i < n → g.z0 + d * (i + 1 / 2) ∈ g.tb := by
    intro i hi
    rw [tb, tang_eq]
    refine List.mem_iff_getElem.2 ⟨i, ?_, ?_⟩
    · simp; omega
    · simp
      ring
  classical
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest (fun k : ℕ => k = 0 ∨ g.z0 + d * ((k : ℝ) - 1 / 2) ≤ u) n :=
    ⟨_, rfl⟩
  have kn : k ≤ n := hk ▸ Nat.findGreatest_le n
  have kP : k = 0 ∨ g.z0 + d * ((k : ℝ) - 1 / 2) ≤ u := by
    rw [hk]
    exact Nat.findGreatest_spec (P := fun k : ℕ => k = 0 ∨ g.z0 + d * ((k : ℝ) - 1 / 2) ≤ u)
      (Nat.zero_le n) (Or.inl rfl)
  have kup : k < n → v ≤ g.z0 + d * ((k : ℝ) + 1 / 2) := by
    intro hkn
    have nP := Nat.findGreatest_is_greatest
      (P := fun k : ℕ => k = 0 ∨ g.z0 + d * ((k : ℝ) - 1 / 2) ≤ u) (n := n) (k := k + 1)
      (by rw [← hk]; omega) hkn
    push Not at nP
    have h1 := nP.2
    push_cast at h1
    have h2 := hb _ (tbmem k hkn)
    by_contra h3
    exact h2 ⟨by nlinarith, not_le.1 h3⟩
  have node : g.z0 + d * (k : ℝ) ∈ g.tang := by
    rw [tang_eq]; exact List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩
  have sc0 := h.sc0
  refine ⟨-(g.z0 + d * k) / g.sc, (g.z0 + d * k) * (g.z0 + d * k) / (2 * g.sc), fun z hz => ?_⟩
  rw [h.tmin_eq node fun y hy => ?_]
  · unfold tline; field_simp; ring
  rw [tang_eq] at hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
  have jn : j ≤ n := Nat.lt_succ_iff.1 (List.mem_range.1 hj)
  have diff : g.tline (g.z0 + d * j) z - g.tline (g.z0 + d * k) z
      = d * ((j : ℝ) - k) * (g.z0 + d * (((j : ℝ) + k) / 2) - z) / g.sc := by
    unfold tline; field_simp; ring
  have key : 0 ≤ d * ((j : ℝ) - k) * (g.z0 + d * (((j : ℝ) + k) / 2) - z) := by
    rcases lt_trichotomy j k with c | c | c
    · have c' : (j : ℝ) + 1 ≤ k := by exact_mod_cast c
      have kk : g.z0 + d * ((k : ℝ) - 1 / 2) ≤ u := by
        rcases kP with k0 | k1
        · omega
        · exact k1
      have : g.z0 + d * (((j : ℝ) + k) / 2) - z ≤ 0 := by
        have := hz.1
        nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos d0.le (by linarith)) this
    · subst c; simp
    · have c' : (k : ℝ) + 1 ≤ j := by exact_mod_cast c
      have := kup (lt_of_lt_of_le c jn)
      have : 0 ≤ g.z0 + d * (((j : ℝ) + k) / 2) - z := by
        have := hz.2
        nlinarith
      exact mul_nonneg (mul_nonneg d0.le (by linarith)) this
  have : 0 ≤ g.tline (g.z0 + d * j) z - g.tline (g.z0 + d * k) z := by
    rw [diff]; exact div_nonneg key sc0.le
  linarith

theorem area_nonneg (z : ℝ) : 0 ≤ g.area z := by
  have sc0 := h.sc0
  have c0 := h.c0
  have s0 := h.ss0
  have sig0 := h.sig0
  unfold area
  split_ifs with h1 h2 h3 h4
  · exact le_rfl
  · positivity
  · positivity
  · have : 0 ≤ (z - g.ss) * g.sig / g.c := div_nonneg (mul_nonneg (by linarith) sig0.le) c0.le
    have : 0 ≤ g.ss ^ 2 / (2 * g.sc) := by positivity
    linarith
  · have a : 0 ≤ g.Ts - z := by linarith [not_le.1 h2]
    have b : g.Ts - z ≤ g.ss := by
      unfold Ts; linarith [not_le.1 h4]
    have e : g.ss ^ 2 / (2 * g.sc) ≤ g.sig ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := h.sc_le
      unfold ss sc
      have := mul_nonneg (mul_nonneg h.s0.le (sq_nonneg g.sig)) (show 0 ≤ 2 * g.c - g.s by linarith)
      nlinarith
    have : (g.Ts - z) ^ 2 / (2 * g.sc) ≤ g.ss ^ 2 / (2 * g.sc) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ a b 2) (by positivity)
    linarith

theorem le_aneg (z : ℝ) : -(10000 * g.area z) ≤ g.aneg z := by
  have sc0 := h.sc0
  unfold area aneg
  split_ifs with h1 h2 h3 h4
  · simp
  · exact le_rfl
  · have := h.tmin_ge z
    have e : z * z / (2 * g.sc) = z ^ 2 / (2 * g.sc) := by ring
    rw [e] at this
    linarith
  · exact le_rfl
  · exact le_of_eq (by ring)

/-- `aneg` on each of its four regions, closed. -/
theorem aneg_top {z : ℝ} (z1 : g.Ts ≤ z) : g.aneg z = -(10000 * g.sig ^ 2) := by
  have : 0 < g.Ts := add_pos h.ss0 (lt_of_lt_of_le h.ss0 h.ss_le)
  rw [aneg, if_neg (by linarith), if_pos z1]

theorem aneg_quad {z : ℝ} (z1 : g.scn ≤ z) (z2 : z ≤ g.Ts) :
    g.aneg z = 10000 * ((g.Ts - z) ^ 2 / (2 * g.sc) - g.sig ^ 2) := by
  have s0 := h.ss0
  have le := h.ss_le
  have s := h.s0.ne'
  have c := h.c0.ne'
  rcases eq_or_lt_of_le z2 with rfl | z2
  · rw [h.aneg_top le_rfl]; simp
  rw [aneg, if_neg (by linarith), if_neg (not_le.2 z2)]
  split_ifs with h3 h4
  · -- `z ≤ ss ≤ scn ≤ z`
    have e1 : z = g.ss := le_antisymm h3 (le.trans z1)
    have e2 : g.scn = g.ss := le_antisymm (e1 ▸ z1) le
    have e3 : g.c = g.s := mul_right_cancel₀ h.sig0.ne' e2
    rw [e1, h.tmin_ss, Ts, e2]
    unfold ss sc
    rw [e3]; field_simp; ring
  · have e : z = g.scn := le_antisymm h4 z1
    rw [e, Ts]
    unfold ss scn sc
    field_simp; ring
  · rfl

theorem aneg_mid {z : ℝ} (z1 : g.ss ≤ z) (z2 : z ≤ g.scn) :
    g.aneg z = -(10000 * (g.ss ^ 2 / (2 * g.sc) + (z - g.ss) * g.sig / g.c)) := by
  have s0 := h.ss0
  have lt : z < g.Ts := by unfold Ts; linarith
  rw [aneg, if_neg (by linarith), if_neg (not_le.2 lt)]
  split_ifs with h3
  · have e : z = g.ss := le_antisymm h3 z1
    rw [e, h.tmin_ss]
    ring
  · rfl

theorem aneg_low {z : ℝ} (z1 : 0 < z) (z2 : z ≤ g.ss) : g.aneg z = 10000 * g.tmin z := by
  have s0 := h.ss0
  have le := h.ss_le
  have lt : z < g.Ts := by unfold Ts; linarith
  rw [aneg, if_neg (not_le.2 z1), if_neg (not_le.2 lt), if_pos z2]

/-- `aneg` is convex between break points. -/
theorem aneg_cvx {K u v : ℝ} (huv : u < v) (h0 : g.z0 ≤ K - v)
    (hb : ∀ e, e = g.ss ∨ e = g.scn ∨ e = g.Ts ∨ e ∈ g.tb → ¬ (u < K - e ∧ K - e < v)) :
    ConvexOn ℝ (Icc u v) fun y => g.aneg (K - y) := by
  have s0 := h.ss0
  have zp := h.z0_pos
  have sc0 := h.sc0
  have le := h.ss_le
  have side : ∀ e, e = g.ss ∨ e = g.scn ∨ e = g.Ts ∨ e ∈ g.tb →
      (∀ y ∈ Icc u v, K - y ≤ e) ∨ (∀ y ∈ Icc u v, e ≤ K - y) := by
    intro e he
    rcases le_or_gt (K - e) u with c | c
    · exact Or.inl fun y hy => by linarith [hy.1]
    · have : v ≤ K - e := by
        by_contra c'
        exact hb e he ⟨c, not_le.1 c'⟩
      exact Or.inr fun y hy => by linarith [hy.2]
  rcases side g.Ts (Or.inr (Or.inr (Or.inl rfl))) with t | t
  swap
  · refine (show AffOn _ u v from ⟨0, -(10000 * g.sig ^ 2), fun y hy => ?_⟩).cvx
    rw [h.aneg_top (t y hy)]; ring
  rcases side g.scn (Or.inr (Or.inl rfl)) with m | m
  swap
  · refine cvx_sq (α := 10000 / (2 * g.sc)) (e := g.Ts - K) (β := -(10000 * g.sig ^ 2))
      (by positivity) fun y hy => ?_
    rw [h.aneg_quad (m y hy) (t y hy)]; ring
  rcases side g.ss (Or.inl rfl) with l | l
  swap
  · refine (show AffOn _ u v from ⟨10000 * (g.sig / g.c),
      -(10000 * (g.ss ^ 2 / (2 * g.sc) + (K - g.ss) * g.sig / g.c)), fun y hy => ?_⟩).cvx
    rw [h.aneg_mid (l y hy) (m y hy)]; ring
  have lu : g.z0 ≤ K - v := h0
  have af : AffOn g.tmin (K - v) (K - u) := by
    refine h.tmin_aff (by linarith) ?_ lu ?_
    · have := l u (left_mem_Icc.2 huv.le)
      linarith
    · rintro b hbm ⟨b1, b2⟩
      exact hb b (Or.inr (Or.inr (Or.inr hbm))) ⟨by linarith, by linarith⟩
  obtain ⟨α, β, hαβ⟩ := af
  refine (show AffOn _ u v from ⟨-(10000 * α), 10000 * (α * K + β), fun y hy => ?_⟩).cvx
  rw [h.aneg_low (by linarith [hy.2]) (l y hy),
    hαβ (K - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩]
  ring

/-! ### Chords -/

theorem wid_aff {H u v : ℝ} (huv : u ≤ v)
    (hb : ∀ e, e = 0 ∨ e = g.s * g.a ∨ e = g.c * g.a ∨ e = g.T → ¬ (u < H - e ∧ H - e < v)) :
    AffOn (fun y => g.wid (H - y)) u v := by
  have sc0 := h.sc0
  have s0 := h.s0
  have c0 := h.c0
  have a0 := h.a0
  have as0 : 0 < g.s * g.a := mul_pos s0 a0
  have asac : g.s * g.a ≤ g.c * g.a := mul_le_mul_of_nonneg_right h.sc_le a0.le
  have ac : g.a / g.c = g.s * g.a / g.sc := by
    unfold sc; field_simp
  have side : ∀ e, e = 0 ∨ e = g.s * g.a ∨ e = g.c * g.a ∨ e = g.T →
      (∀ y ∈ Icc u v, H - y ≤ e) ∨ (∀ y ∈ Icc u v, e ≤ H - y) := by
    intro e he
    rcases le_or_gt (H - e) u with c | c
    · exact Or.inl fun y hy => by linarith [hy.1]
    · have : v ≤ H - e := by
        by_contra c'
        exact hb e he ⟨c, not_le.1 c'⟩
      exact Or.inr fun y hy => by linarith [hy.2]
  have zero : ∀ z, z ≤ 0 ∨ g.T ≤ z → g.wid z = 0 := by
    intro z hz
    refine max_eq_left ?_
    rcases hz with hz | hz
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans
        (div_nonpos_of_nonpos_of_nonneg hz sc0.le))
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) sc0.le)
  have T2 : g.T = g.s * g.a + g.c * g.a := rfl
  have dv : ∀ p q : ℝ, p ≤ q → p / g.sc ≤ q / g.sc := fun p q c =>
    div_le_div_of_nonneg_right c sc0.le
  rcases side 0 (Or.inl rfl) with p | p
  · exact ⟨0, 0, fun y hy => by simp [zero _ (Or.inl (p y hy))]⟩
  rcases side g.T (Or.inr (Or.inr (Or.inr rfl))) with q | q
  swap
  · exact ⟨0, 0, fun y hy => by simp [zero _ (Or.inr (q y hy))]⟩
  have nn : ∀ z, 0 ≤ z → z ≤ g.T → g.wid z = min (min (z / g.sc) (g.a / g.c)) ((g.T - z) / g.sc) := by
    intro z z1 z2
    refine max_eq_right (le_min (le_min ?_ ?_) ?_)
    · exact div_nonneg z1 sc0.le
    · exact (div_pos a0 c0).le
    · exact div_nonneg (by linarith) sc0.le
  rcases side (g.s * g.a) (Or.inr (Or.inl rfl)) with r | r
  · refine ⟨-1 / g.sc, H / g.sc, fun y hy => ?_⟩
    have := p y hy; have := q y hy; have := r y hy
    show g.wid (H - y) = _
    rw [nn _ (by linarith) (by linarith), ac, min_eq_left (dv _ _ (by linarith)),
      min_eq_left (dv _ _ (by linarith))]
    ring
  rcases side (g.c * g.a) (Or.inr (Or.inr (Or.inl rfl))) with w | w
  · refine ⟨0, g.a / g.c, fun y hy => ?_⟩
    have := p y hy; have := q y hy; have := r y hy; have := w y hy
    show g.wid (H - y) = _
    rw [nn _ (by linarith) (by linarith), ac, min_eq_right (dv _ _ (by linarith)),
      min_eq_left (dv _ _ (by linarith))]
    ring
  · refine ⟨1 / g.sc, (g.T - H) / g.sc, fun y hy => ?_⟩
    have := p y hy; have := q y hy; have := w y hy
    show g.wid (H - y) = _
    rw [nn _ (by linarith) (by linarith), ac,
      min_eq_right (le_min (dv _ _ (by linarith)) (dv _ _ (by linarith)))]
    ring

theorem lo_nonneg (t : ℝ) : 0 ≤ g.lo t := by
  have s0 := h.s0
  have c0 := h.c0
  unfold lo
  split_ifs with c
  · have : 0 ≤ g.c / g.s := (div_pos c0 s0).le
    nlinarith
  · exact mul_nonneg (div_pos s0 c0).le (not_le.1 c).le

theorem chordAt_lo {ta tb sh t : ℝ} (hk : tb + sh ≤ 0 ∨ 0 ≤ ta + sh) (hab : ta < tb)
    (ht : t ∈ Icc ta tb) :
    (g.chordAt ((ta + tb) * (1 / 2)) sh).lA + (g.chordAt ((ta + tb) * (1 / 2)) sh).lB * t
      = g.lo (t + sh) := by
  obtain ⟨t1, t2⟩ := ht
  simp only [chordAt, lo]
  rcases hk with c | c
  · have m : (ta + tb) * (1 / 2) + sh ≤ 0 := by linarith
    rw [if_pos m, if_pos m, if_pos (show t + sh ≤ 0 by linarith)]
    ring
  · have m : ¬ (ta + tb) * (1 / 2) + sh ≤ 0 := by linarith
    rw [if_neg m, if_neg m]
    split_ifs with d
    · have e : t + sh = 0 := le_antisymm d (by linarith)
      have e' : t = -sh := by linarith
      rw [e, e']; ring
    · ring

theorem chordAt_hi {ta tb sh t : ℝ} (hk : tb + sh ≤ g.tp ∨ g.tp ≤ ta + sh) (hab : ta < tb)
    (ht : t ∈ Icc ta tb) :
    (g.chordAt ((ta + tb) * (1 / 2)) sh).uA + (g.chordAt ((ta + tb) * (1 / 2)) sh).uB * t
      = g.hi (t + sh) := by
  obtain ⟨t1, t2⟩ := ht
  simp only [chordAt, hi]
  rcases hk with c | c
  · have m : (ta + tb) * (1 / 2) + sh ≤ g.tp := by linarith
    rw [if_pos m, if_pos m, if_pos (show t + sh ≤ g.tp by linarith)]
    ring
  · have m : ¬ (ta + tb) * (1 / 2) + sh ≤ g.tp := by linarith
    rw [if_neg m, if_neg m]
    split_ifs with d
    · have e : t + sh = g.tp := le_antisymm d (by linarith)
      have e' : t = g.tp - sh := by linarith
      rw [e, e']; ring
    · ring

theorem slopes_ne (two : Bool) (mid : ℝ) : ∀ f ∈ linesOf (g.chords two mid), f.2 ≠ 0 := by
  have a : g.s / g.c ≠ 0 := (div_pos h.s0 h.c0).ne'
  have b : g.c / g.s ≠ 0 := (div_pos h.c0 h.s0).ne'
  intro f hf
  obtain ⟨e, he, hf⟩ := List.mem_flatMap.1 hf
  have : ∃ sh, e = g.chordAt mid sh := by
    unfold chords at he
    split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl <;> exact ⟨_, rfl⟩
    · exact ⟨_, he⟩
  obtain ⟨sh, rfl⟩ := this
  rcases List.mem_append.1 hf with hf | hf <;> obtain ⟨L, _, rfl⟩ := List.mem_map.1 hf <;>
    simp only [chordAt] <;> split_ifs <;> simp [a, b, h.s0.ne', h.c0.ne']

/-! ### The strips -/

theorem total_eq (two : Bool) {ta tb t y : ℝ} (hab : ta < tb) (ht : t ∈ Icc ta tb)
    (k0 : tb ≤ 0 ∨ 0 ≤ ta) (kp : tb ≤ g.tp ∨ g.tp ≤ ta)
    (k1 : two = true → (tb + 1 ≤ 0 ∨ 0 ≤ ta + 1) ∧ (tb + 1 ≤ g.tp ∨ g.tp ≤ ta + 1)) :
    total g.base (g.chords two ((ta + tb) * (1 / 2))) t y = g.G two t y := by
  have l0 := h.chordAt_lo (sh := 0) (t := t) (by simpa using k0) hab ht
  have u0 := h.chordAt_hi (sh := 0) (t := t) (by simpa using kp) hab ht
  rw [add_zero] at l0 u0
  cases two
  · simp only [total, chords, G, vline, Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_assoc y, u0, l0]
  · have l1 := h.chordAt_lo (sh := 1) (t := t) (k1 rfl).1 hab ht
    have u1 := h.chordAt_hi (sh := 1) (t := t) (k1 rfl).2 hab ht
    simp only [total, chords, G, vline, if_true, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, add_assoc y, u0, l0, u1, l1]

theorem base_cvx {u v : ℝ} (hu : -g.T ≤ u) (huv : u ≤ v) (hv : v ≤ 5 / 4)
    (hno : ∀ x ∈ g.hor, ¬ (u < x ∧ x < v)) : ConvexOn ℝ (Icc u v) g.base := by
  rcases eq_or_lt_of_le huv with rfl | huv
  · refine (show AffOn g.base u u from ⟨0, g.base u, fun x hx => ?_⟩).cvx
    rw [le_antisymm hx.2 hx.1]; ring
  have full : ∀ x ∈ g.horFull, ¬ (u < x ∧ x < v) := by
    rintro x hx ⟨a, b⟩
    exact hno x (List.mem_filter.2 ⟨hx, decide_eq_true ⟨by linarith, by linarith⟩⟩) ⟨a, b⟩
  have H1 : ∀ H, H ∈ [(0 : ℝ), 3 / 4, 1, 5 / 4] →
      AffOn (fun y => g.wid (H - y)) u v := by
    intro H hH
    refine h.wid_aff huv.le fun e he => full _ ?_
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨H, hH, ?_⟩)))
    rcases he with rfl | rfl | rfl | rfl <;> simp
  have hm : AffOn g.hmass u v := by
    unfold hmass
    exact ((((H1 0 (by simp)).const_mul 4188).add ((H1 (3 / 4) (by simp)).const_mul 348)).add
      ((H1 1 (by simp)).const_mul 2068)).add ((H1 (5 / 4) (by simp)).const_mul 1228)
  have an : ConvexOn ℝ (Icc u v) fun y => g.aneg (3 / 2 - g.off - y) := by
    refine h.aneg_cvx huv (by unfold z0; linarith) fun e he => full _ ?_
    rcases he with rfl | rfl | rfl | he
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨g.ss, by simp, rfl⟩)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨g.scn, by simp, rfl⟩)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨g.Ts, by simp, rfl⟩)))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))
  exact an.add hm.cvx

theorem strip {two : Bool} {ta tb : ℝ} (hab : ta < tb)
    (k0 : tb ≤ 0 ∨ 0 ≤ ta) (kp : tb ≤ g.tp ∨ g.tp ≤ ta)
    (k1 : two = true → (tb + 1 ≤ 0 ∨ 0 ≤ ta + 1) ∧ (tb + 1 ≤ g.tp ∨ g.tp ≤ ta + 1))
    (ok : g.StripOK two ta tb) :
    ∀ t ∈ Icc ta tb, ∀ y ∈ Icc (-g.T) (5 / 4), g.G two t y ≤ 0 := by
  have T0 : 0 < g.T := add_pos (mul_pos h.s0 h.a0) (mul_pos h.c0 h.a0)
  have eq : ∀ t ∈ Icc ta tb, ∀ y, total g.base (g.chords two ((ta + tb) * (1 / 2))) t y
      = g.G two t y := fun t ht y => h.total_eq two hab ht k0 kp k1
  have horm : ∀ y ∈ g.horFull, -g.T ≤ y → y ≤ 5 / 4 → y ∈ g.hor := fun y hy a b =>
    List.mem_filter.2 ⟨hy, decide_eq_true ⟨a, b⟩⟩
  have mina : -g.T ∈ g.hor := horm _ (List.mem_append_right _ (by simp)) le_rfl (by linarith)
  have maxa : (5 / 4 : ℝ) ∈ g.hor := horm _ (List.mem_append_right _ (by simp)) (by linarith) le_rfl
  have tm : ∀ t, t = ta ∨ t = tb → t ∈ Icc ta tb := by
    rintro t (rfl | rfl)
    · exact left_mem_Icc.2 hab.le
    · exact right_mem_Icc.2 hab.le
  intro t ht y hy
  rw [← eq t ht y]
  refine strip_principle g.base _ g.hor (-g.T) (5 / 4) ta tb (h.slopes_ne _ _)
    (fun u v a b c d => h.base_cvx a b c d) mina maxa ?_ ?_ ?_ ?_ t ht y hy
  · intro t ht y hy _ _
    rw [eq t (tm t ht)]
    exact ok.VA t ht y hy
  · intro t ht f hf a b
    rw [eq t (tm t ht)]
    exact ok.VB t ht f hf a b
  · intro f hf y hy a b _ _
    rw [eq _ ⟨a.le, b.le⟩]
    exact ok.VC f hf y hy a b
  · intro f hf f' hf' ne t e a b c d
    rw [eq t ⟨a.le, b.le⟩]
    exact ok.VD f hf f' hf' ne t e a b c d

/-- **Every position**: the lines carry at most `10000 ×` the area of the inner square below `3/2`. -/
theorem lines_le
    (ok0 : g.StripOK true (-(g.s * g.a)) (g.c * g.a - 1))
    (ok1 : g.c * g.a - 1 < 0 → g.StripOK false (g.c * g.a - 1) 0)
    (ok2 : 0 < g.tp → g.StripOK false 0 g.tp)
    (ok3 : g.tp < 1 - g.s * g.a → g.StripOK false g.tp (1 - g.s * g.a))
    (t : ℝ) (t1 : -(g.s * g.a) ≤ t) (t2 : t ≤ 1 - g.s * g.a) (y : ℝ) :
    g.lines (decide (t ≤ g.c * g.a - 1)) t y ≤ 10000 * g.area (3 / 2 - g.off - y) := by
  have s0 := h.s0
  have c0 := h.c0
  have a0 := h.a0
  have T0 : 0 < g.T := add_pos (mul_pos s0 a0) (mul_pos c0 a0)
  have tp0 := h.tp0
  have cut1 := h.cut1
  have cut2 := h.cut2
  have an := h.area_nonneg (3 / 2 - g.off - y)
  have lam_hi : ∀ z, 5 / 4 ≤ z → LamR z = 6756 / 4 + 6438 / 4 + 3662 / 4 + 5000 / 4 + 6816 / 4 := by
    intro z hz
    have e : ∀ l : ℝ, l ≤ 1 → cl z l = 1 / 4 := by
      intro l hl
      rw [cl, min_eq_right (by linarith), max_eq_right (by norm_num)]
    rw [LamR, e 0 (by norm_num), e (1 / 4) (by norm_num), e (1 / 2) (by norm_num),
      e (3 / 4) (by norm_num), e 1 le_rfl]
    ring
  have lam_lo : ∀ z, z ≤ 0 → LamR z = 0 := by
    intro z hz
    have e : ∀ l : ℝ, 0 ≤ l → cl z l = 0 := by
      intro l hl
      exact max_eq_left ((min_le_left _ _).trans (by linarith))
    rw [LamR, e 0 le_rfl, e (1 / 4) (by norm_num), e (1 / 2) (by norm_num),
      e (3 / 4) (by norm_num), e 1 (by norm_num)]
    ring
  have widz : ∀ z, z ≤ 0 ∨ g.T ≤ z → g.wid z = 0 := by
    intro z hz
    refine max_eq_left ?_
    rcases hz with hz | hz
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans
        (div_nonpos_of_nonpos_of_nonneg hz h.sc0.le))
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h.sc0.le)
  -- the chord ends inside the square
  have hi_le : ∀ t, g.hi t ≤ g.T := by
    intro t
    unfold hi
    split_ifs with c
    · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 c) (div_pos s0 c0).le
      linarith
    · have := mul_nonneg (sub_nonneg.2 (not_le.1 c).le) (div_pos c0 s0).le
      nlinarith
  have vl : ∀ t, 5 / 4 ≤ y → g.lo t ≤ g.hi t → g.vline t y = 0 := by
    intro t hy hl
    have := h.lo_nonneg t
    rw [vline, lam_hi _ (by linarith), lam_hi _ (by linarith)]
    ring
  have lohi : ∀ t, -(g.s * g.a) ≤ t → t ≤ g.c * g.a → g.lo t ≤ g.hi t := by
    intro t a b
    have sc : g.s / g.c ≤ g.c / g.s := by
      rw [div_le_div_iff₀ c0 s0]
      nlinarith [h.sc_le]
    have e1 : g.c / g.s * (g.s * g.a) = g.c * g.a := by field_simp
    have e2 : g.s / g.c * (g.c * g.a) = g.s * g.a := by field_simp
    have p : 0 < g.s / g.c := div_pos s0 c0
    have q : 0 < g.c / g.s := div_pos c0 s0
    have T2 : g.T = g.s * g.a + g.c * g.a := rfl
    have tpd : g.tp = g.c * g.a - g.s * g.a := rfl
    unfold lo hi
    split_ifs with c d d
    · -- both on the left
      have : 0 ≤ (t + g.s * g.a) * (g.c / g.s + g.s / g.c) := mul_nonneg (by linarith) (by linarith)
      have e3 : g.s / g.c * g.tp = g.s / g.c * (g.c * g.a) - g.s / g.c * (g.s * g.a) := by
        rw [tpd]; ring
      have le1 : g.s / g.c * (g.s * g.a) ≤ g.s / g.c * (g.c * g.a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.sc_le a0.le) p.le
      nlinarith
    · exact absurd (c.trans tp0) d
    · -- lower right, upper left
      have e3 : g.s / g.c * g.tp = g.s * g.a - g.s / g.c * (g.s * g.a) := by
        rw [tpd, mul_sub, e2]
      have le1 : g.s / g.c * (g.s * g.a) ≤ g.s * g.a := by
        have : g.s / g.c ≤ 1 := (div_le_one c0).2 h.sc_le
        nlinarith [mul_pos s0 a0]
      nlinarith
    · have e3 : g.c / g.s * g.tp = g.c / g.s * (g.c * g.a) - g.c * g.a := by
        rw [tpd, mul_sub, e1]
      have : 0 ≤ (g.c * g.a - t) * (g.c / g.s + g.s / g.c) := mul_nonneg (by linarith) (by linarith)
      have e4 : g.s / g.c * (g.c * g.a) = g.s * g.a := e2
      have T3 : g.T = g.s * g.a + g.c * g.a := rfl
      nlinarith
  have two_le : decide (t ≤ g.c * g.a - 1) = true → t + 1 ≤ g.c * g.a := by
    intro c
    have := of_decide_eq_true c
    linarith
  have tac : t ≤ g.c * g.a := by
    have : 1 - g.s * g.a ≤ g.c * g.a := by
      have := h.csum
      have := mul_le_mul_of_nonneg_left h.a1 (add_pos c0 s0).le
      nlinarith
    linarith
  have l1 : g.lo t ≤ g.hi t := lohi t t1 tac
  have l2 : decide (t ≤ g.c * g.a - 1) = true → g.lo (t + 1) ≤ g.hi (t + 1) := fun c =>
    lohi (t + 1) (by linarith) (two_le c)
  have lines_eq : ∀ two, g.lines two t y = g.G two t y - g.aneg (3 / 2 - g.off - y) := by
    intro two; simp only [lines, G, base]; ring
  rcases lt_or_ge (5 / 4 : ℝ) y with yh | yh
  · have z : g.lines (decide (t ≤ g.c * g.a - 1)) t y = 0 := by
      have hm : g.hmass y = 0 := by
        rw [hmass, widz _ (Or.inl (by linarith)), widz _ (Or.inl (by linarith)),
          widz _ (Or.inl (by linarith)), widz _ (Or.inl (by linarith))]
        ring
      rw [lines, hm, vl t yh.le l1]
      split_ifs with c
      · rw [vl (t + 1) yh.le (l2 c)]; ring
      · ring
    rw [z]; linarith
  rcases lt_or_ge y (-g.T) with yl | yl
  · have z : g.lines (decide (t ≤ g.c * g.a - 1)) t y = 0 := by
      have v0 : ∀ t, g.lo t ≤ g.hi t → g.vline t y = 0 := by
        intro t hl
        have := hi_le t
        rw [vline, lam_lo _ (by linarith), lam_lo _ (by linarith), sub_zero]
      have hm : g.hmass y = 0 := by
        rw [hmass, widz _ (Or.inr (by linarith)), widz _ (Or.inr (by linarith)),
          widz _ (Or.inr (by linarith)), widz _ (Or.inr (by linarith))]
        ring
      rw [lines, hm, v0 t l1]
      split_ifs with c
      · rw [v0 (t + 1) (l2 c)]; ring
      · ring
    rw [z]; linarith
  -- the range of the vertex check
  have key : g.G (decide (t ≤ g.c * g.a - 1)) t y ≤ 0 := by
    have ym : y ∈ Icc (-g.T) (5 / 4) := ⟨yl, yh⟩
    have asac : -(g.s * g.a) < g.c * g.a - 1 := by
      have := h.csum
      have := mul_le_mul_of_nonneg_left h.a1 (add_pos c0 s0).le
      nlinarith
    have as0 := mul_pos s0 a0
    rcases le_or_gt t (g.c * g.a - 1) with c | c
    · rw [decide_eq_true c]
      refine h.strip asac (Or.inl cut1) (Or.inl (by linarith)) (fun _ => ?_) ok0 t ⟨t1, c⟩ y ym
      exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
    · rw [decide_eq_false (not_le.2 c)]
      have no : (false = true) → False := Bool.false_ne_true
      rcases le_or_gt t 0 with d | d
      · have lt : g.c * g.a - 1 < 0 := lt_of_lt_of_le c d
        exact h.strip lt (Or.inl le_rfl) (Or.inl tp0) (fun e => (no e).elim) (ok1 lt) t
          ⟨c.le, d⟩ y ym
      rcases le_or_gt t g.tp with e | e
      · have lt : 0 < g.tp := lt_of_lt_of_le d e
        exact h.strip lt (Or.inr le_rfl) (Or.inl le_rfl) (fun e => (no e).elim) (ok2 lt) t
          ⟨d.le, e⟩ y ym
      · have lt : g.tp < 1 - g.s * g.a := lt_of_lt_of_le e t2
        exact h.strip lt (Or.inr tp0) (Or.inr le_rfl) (fun e => (no e).elim) (ok3 lt) t
          ⟨e.le, t2⟩ y ym
  have la := h.le_aneg (3 / 2 - g.off - y)
  rw [lines_eq]
  linarith

end Good

end Sq

end SquareCover.Layer.Side
