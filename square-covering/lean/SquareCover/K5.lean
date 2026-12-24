/-
  k = 5: 26 closed unit squares cannot cover a square of side greater than 5.

  Soundness of the checks in `K5Defs`, the reduction "every open unit square has weight at
  most 1" → finite check, and the final theorem.
-/
import SquareCover.Principle
import SquareCover.K5Check
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.TakeWhile
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SquareCover.K5

open List

/-! ### Sorting and the sliding window -/

def Sorted (l : List UV) : Prop := l.Pairwise fun a b => a.v ≤ b.v

def wt (l : List UV) : Nat := (l.map fun e => e.pt.w).sum

theorem ins_perm (a : UV) : ∀ l, (ins a l).Perm (a :: l)
  | [] => .refl _
  | b :: l => by
      simp only [ins]
      split
      · exact .refl _
      · exact ((ins_perm a l).cons b).trans (.swap a b l)

theorem ins_sorted (a : UV) : ∀ l, Sorted l → Sorted (ins a l)
  | [], _ => by simp [ins, Sorted]
  | b :: l, h => by
      have hb := pairwise_cons.1 h
      simp only [ins]
      split
      next hab =>
        have hab : a.v ≤ b.v := Nat.le_of_ble_eq_true hab
        refine pairwise_cons.2 ⟨fun c hc => ?_, h⟩
        rcases mem_cons.1 hc with rfl | hc
        · exact hab
        · exact hab.trans (hb.1 c hc)
      next hab =>
        have hba : b.v ≤ a.v := by
          rw [Nat.ble_eq] at hab; omega
        refine pairwise_cons.2 ⟨fun c hc => ?_, ins_sorted a l hb.2⟩
        rcases mem_cons.1 ((ins_perm a l).mem_iff.1 hc) with rfl | hc
        · exact hba
        · exact hb.1 c hc

theorem fsort_perm : ∀ l, (fsort l).Perm l
  | [] => .refl _
  | a :: l => (ins_perm a (fsort l)).trans ((fsort_perm l).cons a)

theorem fsort_sorted : ∀ l, Sorted (fsort l)
  | [] => Pairwise.nil
  | a :: l => ins_sorted a _ (fsort_sorted l)

theorem merge_perm : ∀ f l r, (merge f l r).Perm (l ++ r) := by
  intro f l r
  fun_induction merge f l r with
  | case1 l r => exact fsort_perm _
  | case2 f r => simp
  | case3 f a l => simp
  | case4 f a l b r h IH => exact IH.cons a
  | case5 f a l b r h IH => exact (IH.cons b).trans perm_middle.symm

theorem merge_sorted : ∀ f l r, Sorted l → Sorted r → Sorted (merge f l r) := by
  intro f l r
  fun_induction merge f l r with
  | case1 l r => exact fun _ _ => fsort_sorted _
  | case2 f r => exact fun _ h => h
  | case3 f a l => exact fun h _ => h
  | case4 f a l b r h IH =>
      intro hl hr
      have hab : a.v ≤ b.v := Nat.le_of_ble_eq_true h
      have hl' := pairwise_cons.1 hl
      refine pairwise_cons.2 ⟨fun c hc => ?_, IH hl'.2 hr⟩
      rcases mem_append.1 ((merge_perm _ _ _).mem_iff.1 hc) with hc | hc
      · exact hl'.1 c hc
      rcases mem_cons.1 hc with rfl | hc
      · exact hab
      · exact hab.trans ((pairwise_cons.1 hr).1 c hc)
  | case5 f a l b r h IH =>
      intro hl hr
      have hba : b.v ≤ a.v := by rw [Nat.ble_eq] at h; omega
      have hr' := pairwise_cons.1 hr
      refine pairwise_cons.2 ⟨fun c hc => ?_, IH hl hr'.2⟩
      rcases mem_append.1 ((merge_perm _ _ _).mem_iff.1 hc) with hc | hc
      · rcases mem_cons.1 hc with rfl | hc
        · exact hba
        · exact hba.trans ((pairwise_cons.1 hl).1 c hc)
      · exact hr'.1 c hc

theorem mergePairs_perm : ∀ ls, (mergePairs ls).flatten.Perm ls.flatten := by
  intro ls
  fun_induction mergePairs ls with
  | case1 x y r IH =>
      simp only [flatten_cons, ← append_assoc]
      exact (merge_perm _ _ _).append IH
  | case2 l _ => exact .refl _

theorem mergePairs_sorted : ∀ ls, (∀ l ∈ ls, Sorted l) → ∀ l ∈ mergePairs ls, Sorted l := by
  intro ls
  fun_induction mergePairs ls with
  | case1 x y r IH =>
      intro h l hl
      rcases mem_cons.1 hl with rfl | hl
      · exact merge_sorted _ _ _ (h x (by simp)) (h y (by simp))
      · exact IH (fun l hl => h l (by simp [hl])) l hl
  | case2 l _ => exact id

theorem msort_perm : ∀ f ls, (msort f ls).Perm ls.flatten := by
  intro f ls
  fun_induction msort f ls with
  | case1 => exact .refl _
  | case2 _ x => simp
  | case3 ls _ _ => exact fsort_perm _
  | case4 ls f _ _ IH => exact IH.trans (mergePairs_perm _)

theorem msort_sorted : ∀ f ls, (∀ l ∈ ls, Sorted l) → Sorted (msort f ls) := by
  intro f ls
  fun_induction msort f ls with
  | case1 => exact fun _ => Pairwise.nil
  | case2 _ x => exact fun h => h x (by simp)
  | case3 ls _ _ => exact fun _ => fsort_sorted _
  | case4 ls f _ _ IH => exact fun h => IH (mergePairs_sorted _ h)

theorem isort_perm (l : List UV) : (isort l).Perm l := by
  refine (msort_perm _ _).trans ?_
  rw [show (l.map fun a => [a]).flatten = l by induction l <;> simp_all]

theorem isort_sorted (l : List UV) : Sorted (isort l) := by
  refine msort_sorted _ _ fun x hx => ?_
  obtain ⟨a, _, rfl⟩ := mem_map.1 hx
  simp [Sorted]

/-- The weight of the part of `s` within height `N` above its first element is at most `W`. -/
def Good (N W : Nat) : List UV → Prop
  | [] => True
  | h :: t => wt ((h :: t).filter fun e => decide (e.v < h.v + N)) ≤ W

theorem go_sound (N W : Nat) (hN : 0 < N) : ∀ (f : Nat) (l ar : List UV) (sm : Nat),
    go N W f l ar sm = true → Sorted l →
    ∀ pre : List UV, l = pre ++ ar → sm = wt pre →
    (∀ h t, l = h :: t → ∀ e ∈ pre, e.v < h.v + N) →
    ∀ s, s <:+ l → Good N W s := by
  intro f
  induction f with
  | zero => intro l ar sm h; simp [go] at h
  | succ f IH =>
    intro l ar sm hgo hs pre hpre hsm hwin s hsuf
    -- the window at the head of `l` when the whole of it is `pre` plus too-high elements
    cases l with
    | nil =>
      rw [suffix_nil] at hsuf; subst hsuf; trivial
    | cons h t =>
      have hsplit : ∀ (ar' : List UV), h :: t = pre ++ ar' → (∀ e ∈ ar', ¬ e.v < h.v + N) →
          (∀ s', s' <:+ t → Good N W s') → sm ≤ W → Good N W s := by
        intro ar' e1 e2 ht hle
        rcases suffix_cons_iff.1 hsuf with rfl | hsuf'
        · change wt ((h :: t).filter fun e => decide (e.v < h.v + N)) ≤ W
          have : (h :: t).filter (fun e => decide (e.v < h.v + N)) = pre := by
            rw [e1, filter_append, filter_eq_self.2, filter_eq_nil_iff.2, append_nil]
            · intro e he; simpa using e2 e he
            · intro e he; simpa using hwin h t rfl e (by rw [← e1] at *; exact he)
          rw [this, ← hsm]; exact hle
        · exact ht s hsuf'
      have hdrop : ∀ (ar' : List UV), h :: t = pre ++ ar' → pre ≠ [] →
          go N W f t ar' (sm - h.pt.w) = true →
          ∀ s', s' <:+ t → Good N W s' := by
        intro ar' e1 hne hg s' hs'
        cases pre with
        | nil => exact absurd rfl hne
        | cons p pre' =>
          rw [cons_append, cons.injEq] at e1
          obtain ⟨rfl, e1⟩ := e1
          refine IH t ar' _ hg (pairwise_cons.1 hs).2 pre' e1 ?_ ?_ s' hs'
          · simp [hsm, wt]
          · intro h' t' ht' e he
            have h1 := hwin h t rfl e (mem_cons_of_mem _ he)
            have h2 : h.v ≤ h'.v := (pairwise_cons.1 hs).1 h' (by rw [ht']; exact mem_cons_self)
            omega
      cases ar with
      | nil =>
        rw [go] at hgo
        rw [Bool.and_eq_true] at hgo
        have hne : pre ≠ [] := by
          intro e; rw [e] at hpre; simp at hpre
        have hrec := hdrop [] hpre hne hgo.2
        rcases suffix_cons_iff.1 hsuf with rfl | hsuf'
        · refine hsplit [] hpre (by simp) hrec (Nat.le_of_ble_eq_true hgo.1)
        · exact hrec s hsuf'
      | cons a ar =>
        rw [go] at hgo
        split at hgo
        next hcond =>
          have hcond : h.v + N ≤ a.v := Nat.le_of_ble_eq_true hcond
          rw [Bool.and_eq_true] at hgo
          have hne : pre ≠ [] := by
            intro e
            rw [e, nil_append, cons.injEq] at hpre
            rw [← hpre.1] at hcond; omega
          have hrec := hdrop (a :: ar) hpre hne hgo.2
          rcases suffix_cons_iff.1 hsuf with rfl | hsuf'
          · refine hsplit (a :: ar) hpre ?_ hrec (Nat.le_of_ble_eq_true hgo.1)
            intro e he
            have hsa : Sorted (a :: ar) := by
              rw [hpre] at hs; exact (pairwise_append.1 hs).2.1
            have : a.v ≤ e.v := by
              rcases mem_cons.1 he with rfl | he
              · exact le_rfl
              · exact (pairwise_cons.1 hsa).1 e he
            omega
          · exact hrec s hsuf'
        next hcond =>
          have hcond : a.v < h.v + N := by
            rw [Nat.ble_eq] at hcond; omega
          refine IH (h :: t) ar _ hgo hs (pre ++ [a]) (by simpa using hpre) ?_ ?_ s hsuf
          · simp [hsm, wt]
          · intro h' t' ht' e he
            rw [cons.injEq] at ht'
            obtain ⟨rfl, rfl⟩ := ht'
            rcases mem_append.1 he with he | he
            · exact hwin h t rfl e he
            · rw [mem_singleton.1 he]; exact hcond

/-- What `checkSample` guarantees: points whose coordinates differ by less than `N` in both
directions have total weight at most 1000. -/
theorem checkSample_sound (pts : List Pt) (hnd : pts.Nodup) (p q : Nat) (hq : 0 < q)
    (h : checkSample pts p q = true) (F : List Pt) (hF : F.Nodup) (hsub : F ⊆ pts)
    (hu : ∀ a ∈ F, ∀ b ∈ F, (toUV p q a).u < (toUV p q b).u + 6 * (q * q + p * p))
    (hv : ∀ a ∈ F, ∀ b ∈ F, (toUV p q a).v < (toUV p q b).v + 6 * (q * q + p * p)) :
    (F.map Pt.w).sum ≤ 1000 := by
  set N := 6 * (q * q + p * p) with hNdef
  have hN : 0 < N := by
    have : 0 < q * q := Nat.mul_pos hq hq
    omega
  by_cases hne : F = []
  · simp [hne]
  set L := isort (pts.map (toUV p q)) with hL
  have hLmem : ∀ a ∈ F, toUV p q a ∈ L := fun a ha =>
    (isort_perm _).mem_iff.2 (mem_map_of_mem (hsub ha))
  -- lowest `u` and lowest `v` in `F`
  have min_of : ∀ g : Pt → Nat, ∃ a ∈ F, ∀ b ∈ F, g a ≤ g b := by
    intro g
    obtain ⟨m, hm⟩ : ∃ m, (F.map g).min? = some m := by
      cases hmin : (F.map g).min? with
      | none => simp [hne] at hmin
      | some m => exact ⟨m, rfl⟩
    rw [min?_eq_some_iff] at hm
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hm.1
    exact ⟨a, ha, fun b hb => hm.2 _ (mem_map_of_mem hb)⟩
  obtain ⟨a0, ha0, hmin0⟩ := min_of fun a => (toUV p q a).u
  obtain ⟨a1, ha1, hmin1⟩ := min_of fun a => (toUV p q a).v
  have hall := all_eq_true.1 h (toUV p q a0) (hLmem a0 ha0)
  rw [← hNdef] at hall
  set st := L.filter fun b => Nat.ble (toUV p q a0).u b.u && Nat.blt b.u ((toUV p q a0).u + N)
    with hst
  have hstmem : ∀ a ∈ F, toUV p q a ∈ st := by
    intro a ha
    refine mem_filter.2 ⟨hLmem a ha, ?_⟩
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    exact ⟨hmin0 a ha, hu a ha a0 ha0⟩
  have hsorted : Sorted st := Pairwise.filter _ (isort_sorted _)
  set V0 := (toUV p q a1).v with hV0
  set s := st.dropWhile fun e => decide (e.v < V0) with hs
  have hmem_s : ∀ a ∈ F, toUV p q a ∈ s := by
    intro a ha
    have := hstmem a ha
    rw [← takeWhile_append_dropWhile (p := fun e => decide (e.v < V0)) (l := st)] at this
    rcases mem_append.1 this with h1 | h1
    · have := of_decide_eq_true (mem_takeWhile_imp (p := fun e : UV => decide (e.v < V0)) h1)
      exact absurd (hmin1 a ha) (Nat.not_le.2 this)
    · exact h1
  have hgood : Good N 1000 s :=
    go_sound N 1000 hN _ st st 0 hall hsorted [] rfl rfl (by simp) s (dropWhile_suffix _)
  have hssorted : Sorted s := hsorted.sublist (dropWhile_suffix _).sublist
  cases hsc : s with
  | nil => exact absurd (hmem_s a1 ha1) (by rw [hsc]; exact not_mem_nil)
  | cons x t =>
    have hxV : x.v = V0 := by
      have h1 : ¬ x.v < V0 := by
        have := head?_dropWhile_not (fun e : UV => decide (e.v < V0)) st
        rw [← hs, hsc] at this
        simpa using this
      have h2 : x.v ≤ V0 := by
        have := hmem_s a1 ha1
        rw [hsc] at this
        rcases mem_cons.1 this with e | e
        · rw [hV0, e]
        · rw [hsc] at hssorted
          exact (pairwise_cons.1 hssorted).1 _ e
      omega
    rw [hsc] at hgood
    have hsubw : F.map (toUV p q) ⊆ (x :: t).filter fun e => decide (e.v < x.v + N) := by
      intro e he
      obtain ⟨a, ha, rfl⟩ := mem_map.1 he
      refine mem_filter.2 ⟨hsc ▸ hmem_s a ha, ?_⟩
      rw [decide_eq_true_eq, hxV]
      exact hv a ha a1 ha1
    have hnd' : (F.map (toUV p q)).Nodup :=
      hF.map fun a b e => congrArg UV.pt e
    obtain ⟨l', hperm, hsl⟩ := subperm_of_subset hnd' hsubw
    have h1 : wt l' ≤ wt ((x :: t).filter fun e => decide (e.v < x.v + N)) :=
      (hsl.map _).sum_le_sum (by simp)
    have h2 : wt l' = (F.map Pt.w).sum := by
      unfold wt
      rw [(hperm.map _).sum_eq, map_map]
      rfl
    exact h2 ▸ h1.trans hgood

/-! ### The angle cells -/

/-- `q_{i,j}(t)`. -/
def qr (i j : Int) (t : ℝ) : ℝ := (6 + i) * t ^ 2 - 2 * j * t + (6 - i)

theorem qv_cast (i j n d : Int) (hd : (d : ℝ) ≠ 0) :
    (qv i j n d : ℝ) = d ^ 2 * qr i j (n / d) := by
  unfold qv qr; push_cast; field_simp

theorem qr_pos_of_pos {i j : Int} {s : Nat × Nat} (hs : 0 < s.2) (h : pos i j s = true) :
    0 < qr i j ((s.1 : ℝ) / s.2) := by
  have hd : ((s.2 : Int) : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 : (0 : ℝ) < (qv i j s.1 s.2 : ℝ) := by exact_mod_cast of_decide_eq_true h
  rw [qv_cast i j _ _ hd] at h1
  simp only [Int.cast_natCast] at h1
  exact pos_of_mul_pos_right h1 (sq_nonneg _)

theorem nonpos_sound {i j a b : Int} (hab : a < b) (h : nonpos i j a b = true) (t : ℝ)
    (h1 : (a : ℝ) / D ≤ t) (h2 : t ≤ (b : ℝ) / D) : qr i j t ≤ 0 := by
  have hD : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  simp only [nonpos, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hb⟩, hm⟩ := h
  set α : ℝ := (a : ℝ) / D with hα
  set β : ℝ := (b : ℝ) / D with hβ
  have hαβ : α < β := div_lt_div_of_pos_right (by exact_mod_cast hab) hD
  have qa : qr i j α ≤ 0 := by
    have : (qv i j a D : ℝ) ≤ 0 := by exact_mod_cast ha
    rw [qv_cast i j a D hD.ne'] at this
    exact nonpos_of_mul_nonpos_right this (by positivity)
  have qb : qr i j β ≤ 0 := by
    have : (qv i j b D : ℝ) ≤ 0 := by exact_mod_cast hb
    rw [qv_cast i j b D hD.ne'] at this
    exact nonpos_of_mul_nonpos_right this (by positivity)
  have qm : qr i j α + ((6 + i) * α - j) * (β - α) ≤ 0 := by
    have : ((qv i j a D + ((6 + i) * a - j * D) * (b - a) : Int) : ℝ) ≤ 0 := by
      exact_mod_cast hm
    have e : ((qv i j a D + ((6 + i) * a - j * D) * (b - a) : Int) : ℝ)
        = (D : ℝ) ^ 2 * (qr i j α + ((6 + i) * α - j) * (β - α)) := by
      push_cast
      rw [qv_cast i j a D hD.ne', ← hα, hα, hβ]
      field_simp
    rw [e] at this
    exact nonpos_of_mul_nonpos_right this (by positivity)
  set l := (t - α) / (β - α) with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) (by linarith)
  have hl1 : l ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have ht : t = α + l * (β - α) := by
    rw [hl, div_mul_cancel₀ _ (by linarith : β - α ≠ 0)]; ring
  have key : qr i j t = (1 - l) ^ 2 * qr i j α
      + 2 * l * (1 - l) * (qr i j α + ((6 + i) * α - j) * (β - α)) + l ^ 2 * qr i j β := by
    rw [ht]; unfold qr; ring
  rw [key]
  have c1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - l)) qa
  have c2 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg zero_le_two hl0) (by linarith : (0 : ℝ) ≤ 1 - l)) qm
  have c3 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) qb
  linarith

theorem prop_sound {i j k l : Int} (h : prop i j k l = true) (x y : ℝ) :
    qr i j x * qr k l y = qr i j y * qr k l x := by
  simp only [prop, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e1 : ((6 + i) * (-l) : ℝ) = (6 + k) * (-j) := by exact_mod_cast h1
  have e2 : ((6 + i) * (6 - k) : ℝ) = (6 + k) * (6 - i) := by exact_mod_cast h2
  have e3 : ((-j) * (6 - k) : ℝ) = (-l) * (6 - i) := by exact_mod_cast h3
  unfold qr
  linear_combination (2 * x ^ 2 * y - 2 * y ^ 2 * x) * e1 + (x ^ 2 - y ^ 2) * e2
    + (2 * x - 2 * y) * e3

/-- Inside a checked cell every angle is dominated by one of the two sample angles. -/
theorem cell_sound (c : Cell) (h : cellOK c = true) (t : ℝ)
    (h1 : (c.a : ℝ) / D ≤ t) (h2 : t ≤ (c.b : ℝ) / D) :
    ∃ s ∈ [c.s1, c.s2], 0 < s.2 ∧
      ∀ d ∈ diffs, 0 < qr d.1 d.2 t → 0 < qr d.1 d.2 ((s.1 : ℝ) / s.2) := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hab, hs1⟩, hs2⟩, hkind⟩ := h
  have easy_case : ∀ d : Int × Int, easy c d = true → 0 < qr d.1 d.2 t →
      pos d.1 d.2 c.s1 = true ∧ pos d.1 d.2 c.s2 = true := by
    intro d he hpos
    simp only [easy, Bool.or_eq_true, Bool.and_eq_true] at he
    rcases he with hn | hb
    · exact absurd (nonpos_sound hab hn t h1 h2) (not_le.2 hpos)
    · exact hb
  rw [Bool.or_eq_true, Bool.or_eq_true] at hkind
  rcases hkind with (hplain | hpiv) | hroot
  · refine ⟨c.s1, by simp, hs1, fun d hd hpos => ?_⟩
    exact qr_pos_of_pos hs1 (easy_case d (all_eq_true.1 hplain d hd) hpos).1
  · simp only [pivotOK, Bool.and_eq_true, decide_eq_true_eq] at hpiv
    obtain ⟨⟨hv1, hv2⟩, hall⟩ := hpiv
    rw [all_eq_true] at hall
    have p1 : qr c.piv.1 c.piv.2 ((c.s1.1 : ℝ) / c.s1.2) < 0 := by
      have hd : ((c.s1.2 : Int) : ℝ) ≠ 0 := by exact_mod_cast hs1.ne'
      have : (qv c.piv.1 c.piv.2 c.s1.1 c.s1.2 : ℝ) < 0 := by exact_mod_cast hv1
      rw [qv_cast _ _ _ _ hd] at this
      simp only [Int.cast_natCast] at this
      exact neg_of_mul_neg_right this (sq_nonneg _)
    have p2 := qr_pos_of_pos hs2 hv2
    by_cases hpt : qr c.piv.1 c.piv.2 t ≤ 0
    · refine ⟨c.s1, by simp, hs1, fun d hd hpos => ?_⟩
      rcases Bool.or_eq_true _ _ ▸ hall d hd with he | hp
      · exact qr_pos_of_pos hs1 (easy_case d he hpos).1
      · have e := prop_sound hp ((c.s1.1 : ℝ) / c.s1.2) t
        have rhs := mul_neg_of_pos_of_neg hpos p1
        rw [← e] at rhs
        by_contra hc
        exact absurd rhs (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc) hpt))
    · refine ⟨c.s2, by simp, hs2, fun d hd hpos => ?_⟩
      rcases Bool.or_eq_true _ _ ▸ hall d hd with he | hp
      · exact qr_pos_of_pos hs2 (easy_case d he hpos).2
      · have e := prop_sound hp ((c.s2.1 : ℝ) / c.s2.2) t
        have rhs := mul_pos hpos p2
        rw [← e] at rhs
        exact pos_of_mul_pos_left rhs (le_of_lt (not_le.1 hpt))
  · simp only [rootOK, Bool.and_eq_true, decide_eq_true_eq] at hroot
    obtain ⟨⟨⟨hr, hra⟩, hrb⟩, hall⟩ := hroot
    rw [all_eq_true] at hall
    have hD : (0 : ℝ) < (D : ℝ) := by norm_num [D]
    set r : ℝ := (c.root.1 : ℝ) / c.root.2 with hrdef
    -- the two ways a quadratic can cross zero at `r`
    have cross : ∀ d ∈ diffs, 0 < qr d.1 d.2 t →
        (pos d.1 d.2 c.s1 = true ∧ pos d.1 d.2 c.s2 = true) ∨
        (r < t ∧ pos d.1 d.2 c.s2 = true) ∨ (t < r ∧ pos d.1 d.2 c.s1 = true) := by
      intro d hd hpos
      have := hall d hd
      rw [Bool.or_eq_true] at this
      rcases this with he | hx
      · exact .inl (easy_case d he hpos)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hx
      obtain ⟨h0, hx⟩ := hx
      have qr0 : qr d.1 d.2 r = 0 := by
        have hd' : ((c.root.2 : Int) : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
        have : (qv d.1 d.2 c.root.1 c.root.2 : ℝ) = 0 := by exact_mod_cast h0
        rw [qv_cast _ _ _ _ hd'] at this
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hd'
        · simpa using h
      -- `q(t) - q(r) = (t - r) (q'(t)/2 + q'(r)/2)`
      have diff : qr d.1 d.2 t = (t - r) *
          (((6 + d.1) * t - d.2) + ((6 + d.1) * r - d.2)) := by
        have : qr d.1 d.2 t = qr d.1 d.2 t - qr d.1 d.2 r := by rw [qr0, sub_zero]
        rw [this]; unfold qr; ring
      -- the root lies where the derivative has its sign on the whole cell
      have slope : ∀ x : ℝ, qr d.1 d.2 r = 0 → x = t →
          (0 < (6 + d.1) * c.a - d.2 * D → 0 < (6 + d.1) * c.b - d.2 * D →
            0 < (6 + (d.1 : ℝ)) * x - d.2) ∧
          ((6 + d.1) * c.a - d.2 * D < 0 → (6 + d.1) * c.b - d.2 * D < 0 →
            (6 + (d.1 : ℝ)) * x - d.2 < 0) := by
        rintro x - rfl
        have ha : (c.a : ℝ) ≤ x * D := (div_le_iff₀ hD).1 h1
        have hb : x * D ≤ (c.b : ℝ) := (le_div_iff₀ hD).1 h2
        constructor
        · intro pa pb
          have pa' : (0 : ℝ) < (6 + d.1) * c.a - d.2 * D := by exact_mod_cast pa
          have pb' : (0 : ℝ) < (6 + d.1) * c.b - d.2 * D := by exact_mod_cast pb
          refine pos_of_mul_pos_left (b := (D : ℝ)) ?_ hD.le
          rcases le_total (0 : ℝ) (6 + d.1) with h | h
          · nlinarith [mul_le_mul_of_nonneg_left ha h]
          · nlinarith [mul_le_mul_of_nonpos_left hb h]
        · intro pa pb
          have pa' : (6 + d.1) * (c.a : ℝ) - d.2 * D < 0 := by exact_mod_cast pa
          have pb' : (6 + d.1) * (c.b : ℝ) - d.2 * D < 0 := by exact_mod_cast pb
          refine neg_of_mul_neg_left (b := (D : ℝ)) ?_ hD.le
          rcases le_total (0 : ℝ) (6 + d.1) with h | h
          · nlinarith [mul_le_mul_of_nonneg_left hb h]
          · nlinarith [mul_le_mul_of_nonpos_left ha h]
      -- the slope at `r`: `q(r) = 0` and `q` is monotone between `r` and `t`
      have atr : (0 < (6 + d.1) * c.a - d.2 * D → 0 < (6 + d.1) * c.b - d.2 * D →
            0 < (6 + (d.1 : ℝ)) * r - d.2) ∧
          ((6 + d.1) * c.a - d.2 * D < 0 → (6 + d.1) * c.b - d.2 * D < 0 →
            (6 + (d.1 : ℝ)) * r - d.2 < 0) := by
        have ha : (c.a : ℝ) ≤ r * D := by
          have : (c.a : ℝ) * c.root.2 ≤ (c.root.1 : ℝ) * D := by exact_mod_cast hra
          rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hr)]; exact this
        have hb : r * D ≤ (c.b : ℝ) := by
          have : (c.root.1 : ℝ) * D ≤ (c.b : ℝ) * c.root.2 := by exact_mod_cast hrb
          rw [hrdef, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hr)]; exact this
        constructor
        · intro pa pb
          have pa' : (0 : ℝ) < (6 + d.1) * c.a - d.2 * D := by exact_mod_cast pa
          have pb' : (0 : ℝ) < (6 + d.1) * c.b - d.2 * D := by exact_mod_cast pb
          refine pos_of_mul_pos_left (b := (D : ℝ)) ?_ hD.le
          rcases le_total (0 : ℝ) (6 + d.1) with h | h
          · nlinarith [mul_le_mul_of_nonneg_left ha h]
          · nlinarith [mul_le_mul_of_nonpos_left hb h]
        · intro pa pb
          have pa' : (6 + d.1) * (c.a : ℝ) - d.2 * D < 0 := by exact_mod_cast pa
          have pb' : (6 + d.1) * (c.b : ℝ) - d.2 * D < 0 := by exact_mod_cast pb
          refine neg_of_mul_neg_left (b := (D : ℝ)) ?_ hD.le
          rcases le_total (0 : ℝ) (6 + d.1) with h | h
          · nlinarith [mul_le_mul_of_nonneg_left hb h]
          · nlinarith [mul_le_mul_of_nonpos_left ha h]
      rcases hx with ⟨⟨pa, pb⟩, hp⟩ | ⟨⟨pa, pb⟩, hp⟩
      · refine .inr (.inl ⟨?_, hp⟩)
        have s1 := (slope t qr0 rfl).1 pa pb
        have s2 := atr.1 pa pb
        rw [diff] at hpos
        exact sub_pos.1 (pos_of_mul_pos_left hpos (by linarith))
      · refine .inr (.inr ⟨?_, hp⟩)
        have s1 := (slope t qr0 rfl).2 pa pb
        have s2 := atr.2 pa pb
        rw [diff] at hpos
        have : 0 < (r - t) * -(((6 + d.1) * t - d.2) + ((6 + d.1) * r - d.2)) := by
          linear_combination hpos
        exact sub_pos.1 (pos_of_mul_pos_left this (by linarith))
    by_cases htr : t ≤ r
    · refine ⟨c.s1, by simp, hs1, fun d hd hpos => ?_⟩
      rcases cross d hd hpos with h | h | h
      · exact qr_pos_of_pos hs1 h.1
      · exact absurd h.1 (not_lt.2 htr)
      · exact qr_pos_of_pos hs1 h.2
    · refine ⟨c.s2, by simp, hs2, fun d hd hpos => ?_⟩
      rcases cross d hd hpos with h | h | h
      · exact qr_pos_of_pos hs2 h.2
      · exact qr_pos_of_pos hs2 h.2
      · exact absurd h.1 (not_lt.2 (le_of_lt (not_le.1 htr)))

theorem chain_sound (top : Int) : ∀ (x : Int) (l : List Cell), chain top x l = true →
    ∀ t : ℝ, (x : ℝ) / D ≤ t → t < (top : ℝ) / D →
    ∃ c ∈ l, (c.a : ℝ) / D ≤ t ∧ t ≤ (c.b : ℝ) / D
  | x, [], h, t, h1, h2 => by
      have h : top ≤ x := of_decide_eq_true h
      have : (top : ℝ) / D ≤ (x : ℝ) / D :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [D])
      linarith
  | x, c :: l, h, t, h1, h2 => by
      simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases ht : t ≤ (c.b : ℝ) / D
      · exact ⟨c, mem_cons_self, h.1 ▸ h1, ht⟩
      · obtain ⟨c', hc', H⟩ := chain_sound top c.b l h.2 t (le_of_lt (not_le.1 ht)) h2
        exact ⟨c', mem_cons_of_mem _ hc', H⟩

/-! ### The finite facts about the certificate -/

def top : Int := 414213562374

theorem cells_chain : chain top 0 cells = true := by decide +kernel
theorem cells_ok : cells.all cellOK = true := by decide +kernel
theorem cells_samples : cells.all (fun c => decide (c.s1 ∈ samples ∧ c.s2 ∈ samples)) = true := by
  decide +kernel
theorem pts_nodup : pts.Nodup := by decide +kernel
theorem pts_bound : pts.all (fun a => Nat.ble a.x 30 && Nat.ble a.y 30) = true := by
  decide +kernel
theorem pts_symm : pts.all (fun a => decide (⟨a.y, a.x, a.w⟩ ∈ pts)) = true := by decide +kernel
theorem pts_total : (pts.map Pt.w).sum = 26100 := by decide +kernel
theorem top_big : (D + top) ^ 2 > 2 * D ^ 2 := by decide +kernel

/-! ### The reduction from the geometry -/

/-- The position of a lattice point. -/
noncomputable def pos2 (a : Pt) : ℝ × ℝ := ((a.x : ℝ) / 6, (a.y : ℝ) / 6)

theorem mem_diffs (i j : Int) (h : i * i + j * j < 72) : (i, j) ∈ diffs := by
  have hi : -8 ≤ i ∧ i ≤ 8 := by
    have : i * i < 81 := by nlinarith [mul_self_nonneg j]
    constructor <;> nlinarith
  have hj : -8 ≤ j ∧ j ≤ 8 := by
    have : j * j < 81 := by nlinarith [mul_self_nonneg i]
    constructor <;> nlinarith
  refine mem_filter.2 ⟨?_, by simpa using h⟩
  refine mem_flatMap.2 ⟨i, ?_, mem_map.2 ⟨j, ?_, rfl⟩⟩
  · exact mem_map.2 ⟨(i + 8).toNat, mem_range.2 (by omega), by simp only [Int.ofNat_eq_natCast]; omega⟩
  · exact mem_map.2 ⟨(j + 8).toNat, mem_range.2 (by omega), by simp only [Int.ofNat_eq_natCast]; omega⟩

/-- What the reduction needs from a certificate: distinct points of `(1/6)ℤ²` in `[0, 5]²`,
invariant under the diagonal reflection, which pass the check at every sample angle. -/
structure CertOK (pts : List Pt) : Prop where
  nodup : pts.Nodup
  bound : ∀ a ∈ pts, a.x ≤ 30 ∧ a.y ≤ 30
  symm : ∀ a ∈ pts, (⟨a.y, a.x, a.w⟩ : Pt) ∈ pts
  samples : ∀ s ∈ samples, checkSample pts s.1 s.2 = true

theorem k5OK : CertOK pts where
  nodup := pts_nodup
  bound a ha := by
    have := all_eq_true.1 pts_bound a ha
    simpa [Bool.and_eq_true, Nat.ble_eq] using this
  symm a ha := of_decide_eq_true (all_eq_true.1 pts_symm a ha)
  samples := all_samples

/-- Weight bound for a square whose axis direction has `0 ≤ s ≤ c`. -/
theorem weight_le_octant {pts : List Pt} (G : CertOK pts) (z : ℝ × ℝ) (c s : ℝ) (hu : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s)
    (hsc : s ≤ c) (F : List Pt) (hF : F.Nodup) (hsub : F ⊆ pts)
    (hin : ∀ a ∈ F, pos2 a ∈ openSq 1 z c s) : (F.map Pt.w).sum ≤ 1000 := by
  have hc : 0 ≤ c := hs.trans hsc
  set t := s / (1 + c) with ht
  have h1c : (0 : ℝ) < 1 + c := by linarith
  have ht0 : 0 ≤ t := div_nonneg hs h1c.le
  have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have htc : t ^ 2 * (1 + c) = 1 - c := by
    rw [ht]; field_simp; linear_combination hu
  have hts : t * (1 + c) = s := by rw [ht]; field_simp
  have hcc : c * (1 + t ^ 2) = 1 - t ^ 2 := by linear_combination htc
  have hss : s * (1 + t ^ 2) = 2 * t := by linear_combination t * htc - (1 + t ^ 2) * hts
  -- `t ≤ tan (π/8) < top / D`
  have httop : t < (top : ℝ) / D := by
    have hD : (0 : ℝ) < (D : ℝ) := by norm_num [D]
    have h2 : t ^ 2 + 2 * t ≤ 1 := by
      have : s * (1 + t ^ 2) ≤ c * (1 + t ^ 2) := mul_le_mul_of_nonneg_right hsc h1t.le
      rw [hcc, hss] at this; linarith
    have h3 : 2 * (D : ℝ) ^ 2 < ((D : ℝ) + top) ^ 2 := by exact_mod_cast top_big
    rw [lt_div_iff₀ hD]
    have htop : (0 : ℝ) ≤ (top : ℝ) := by norm_num [top]
    by_contra hcon
    have h4 : (D : ℝ) + top ≤ D * (t + 1) := by linarith [not_lt.1 hcon]
    have h5 : ((D : ℝ) + top) ^ 2 ≤ (D * (t + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    have h6 : (D * (t + 1)) ^ 2 ≤ 2 * (D : ℝ) ^ 2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left
        (show (t + 1) ^ 2 ≤ 2 by nlinarith) (sq_nonneg (D : ℝ))]
    linarith
  -- the cell containing `t`
  obtain ⟨cl, hcl, hca, hcb⟩ := chain_sound top 0 cells cells_chain t (by simpa using ht0) httop
  have hok := all_eq_true.1 cells_ok cl hcl
  obtain ⟨⟨p, q⟩, hsmem, hq, hdom⟩ := cell_sound cl hok t hca hcb
  have hsample : (p, q) ∈ samples := by
    have := of_decide_eq_true (all_eq_true.1 cells_samples cl hcl)
    rcases mem_cons.1 hsmem with e | e
    · exact e ▸ this.1
    · exact (mem_singleton.1 e) ▸ this.2
  have hchk := G.samples _ hsample
  -- the sample angle's sides
  have hpq : p < q := by
    have hb := all_eq_true.1 (show samples.all (fun s => decide (s.1 < s.2)) = true by
      decide +kernel) _ hsample
    exact of_decide_eq_true hb
  have hbound : ∀ a ∈ F, a.x ≤ 30 ∧ a.y ≤ 30 := by
    exact fun a ha => G.bound a (hsub ha)
  set N := 6 * (q * q + p * p) with hN
  -- every pair of points of `F` is close in both directions of the sample angle
  have pair : ∀ a ∈ F, ∀ b ∈ F,
      (toUV p q a).u < (toUV p q b).u + N ∧ (toUV p q a).v < (toUV p q b).v + N := by
    intro a ha b hb
    set i : Int := (a.x : Int) - b.x with hi
    set j : Int := (a.y : Int) - b.y with hj
    have hiR : (i : ℝ) = (a.x : ℝ) - b.x := by simp [hi]
    have hjR : (j : ℝ) = (a.y : ℝ) - b.y := by simp [hj]
    have A := hin a ha
    have B := hin b hb
    have hU : |(i : ℝ) * c + j * s| < 6 := by
      have e : (i : ℝ) * c + j * s = 6 * (uc z c s (pos2 a) - uc z c s (pos2 b)) := by
        rw [hiR, hjR]; simp only [uc, pos2]; ring
      rw [e, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      have := abs_sub (uc z c s (pos2 a)) (uc z c s (pos2 b))
      linarith [A.1, B.1]
    have hV : |-(i : ℝ) * s + j * c| < 6 := by
      have e : -(i : ℝ) * s + j * c = 6 * (vc z c s (pos2 a) - vc z c s (pos2 b)) := by
        rw [hiR, hjR]; simp only [vc, pos2]; ring
      rw [e, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      have := abs_sub (vc z c s (pos2 a)) (vc z c s (pos2 b))
      linarith [A.2, B.2]
    have h72 : i * i + j * j < 72 := by
      have e : ((i : ℝ) * c + j * s) ^ 2 + (-(i : ℝ) * s + j * c) ^ 2 = (i : ℝ) * i + j * j := by
        linear_combination ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) * hu
      have u2 := abs_lt.1 hU
      have v2 := abs_lt.1 hV
      have : (i : ℝ) * i + j * j < 72 := by nlinarith
      exact_mod_cast this
    -- the four quadratics are positive at `t`
    have qpos : ∀ k l : Int, (k : ℝ) * c + l * s < 6 → 0 < qr k l t := by
      intro k l h
      have e : qr k l t = (6 - ((k : ℝ) * c + l * s)) * (1 + t ^ 2) := by
        unfold qr; linear_combination (k : ℝ) * hcc + (l : ℝ) * hss
      rw [e]; exact mul_pos (by linarith) h1t
    have u2 := abs_lt.1 hU
    have v2 := abs_lt.1 hV
    have m1 : (i, j) ∈ diffs := mem_diffs _ _ h72
    have m2 : (-i, -j) ∈ diffs := mem_diffs _ _ (by simpa using h72)
    have m3 : (j, -i) ∈ diffs := mem_diffs _ _ (by rw [neg_mul_neg]; omega)
    have m4 : (-j, i) ∈ diffs := mem_diffs _ _ (by rw [neg_mul_neg]; omega)
    have s1 := hdom _ m1 (qpos i j u2.2)
    have s2 := hdom _ m2 (qpos (-i) (-j) (by push_cast; linarith [u2.1]))
    have s3 := hdom _ m3 (qpos j (-i) (by push_cast; linarith [v2.2]))
    have s4 := hdom _ m4 (qpos (-j) i (by push_cast; linarith [v2.1]))
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have toInt : ∀ k l : Int, 0 < qr k l ((p : ℝ) / q) →
        k * ((q : Int) * q - p * p) + l * (2 * p * q) < 6 * ((q : Int) * q + p * p) := by
      intro k l h
      have hd : ((q : Int) : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have h' : (0 : ℝ) < (qv k l p q : ℝ) := by
        rw [qv_cast _ _ _ _ hd]
        exact mul_pos (by positivity) (by simpa only [Int.cast_natCast] using h)
      have h'' : 0 < qv k l p q := by exact_mod_cast h'
      unfold qv at h''
      linarith
    have t1 := toInt _ _ s1
    have t2 := toInt _ _ s2
    have t3 := toInt _ _ s3
    have t4 := toInt _ _ s4
    have hC : p * p ≤ q * q := Nat.mul_le_mul hpq.le hpq.le
    have key : ∀ a ∈ F, (a.x * (2 * p * q) ≤ a.y * (q * q - p * p) + 30 * (2 * p * q)) := by
      intro a ha
      exact le_trans (Nat.mul_le_mul_right _ (hbound a ha).1) (Nat.le_add_left _ _)
    have ka := key a ha
    have kb := key b hb
    have cu : ∀ a : Pt, (((toUV p q a).u : Nat) : Int)
        = a.x * ((q : Int) * q - p * p) + a.y * (2 * p * q) := by
      intro a; simp only [toUV]; push_cast [Nat.cast_sub hC]; ring
    have cv : ∀ a : Pt, a.x * (2 * p * q) ≤ a.y * (q * q - p * p) + 30 * (2 * p * q) →
        (((toUV p q a).v : Nat) : Int)
        = a.y * ((q : Int) * q - p * p) + 30 * (2 * p * q) - a.x * (2 * p * q) := by
      intro a h; simp only [toUV]; push_cast [Nat.cast_sub hC, Nat.cast_sub h]; ring
    have cN : (N : Int) = 6 * ((q : Int) * q + p * p) := by rw [hN]; push_cast; ring
    constructor
    · have : ((toUV p q a).u : Int) < (toUV p q b).u + N := by
        rw [cu, cu, cN]
        rw [hi, hj] at t1
        linear_combination t1
      exact_mod_cast this
    · have : ((toUV p q a).v : Int) < (toUV p q b).v + N := by
        rw [cv a ka, cv b kb, cN]
        rw [hi, hj] at t3
        linear_combination t3
      exact_mod_cast this
  exact checkSample_sound pts G.nodup p q hq hchk F hF hsub
    (fun a ha b hb => (pair a ha b hb).1) (fun a ha b hb => (pair a ha b hb).2)

/-- Every open unit square, at any position and tilt, has weight at most 1000. -/
theorem weight_le {pts : List Pt} (G : CertOK pts) (z : ℝ × ℝ) (c s : ℝ) (hu : c ^ 2 + s ^ 2 = 1) (F : List Pt) (hF : F.Nodup)
    (hsub : F ⊆ pts) (hin : ∀ a ∈ F, pos2 a ∈ openSq 1 z c s) : (F.map Pt.w).sum ≤ 1000 := by
  -- turn the frame by a multiple of 90° so that `c, s ≥ 0`
  obtain ⟨c', s', hu', hc', hs', hin'⟩ : ∃ c' s' : ℝ, c' ^ 2 + s' ^ 2 = 1 ∧ 0 ≤ c' ∧ 0 ≤ s' ∧
      ∀ a ∈ F, pos2 a ∈ openSq 1 z c' s' := by
    have rot : ∀ c s : ℝ, ∀ p, p ∈ openSq 1 z c s → p ∈ openSq 1 z (-s) c := by
      intro c s p hp
      have e1 : uc z (-s) c p = vc z c s p := by simp only [uc, vc]; ring
      have e2 : vc z (-s) c p = -uc z c s p := by simp only [uc, vc]; ring
      exact ⟨e1 ▸ hp.2, by rw [e2, abs_neg]; exact hp.1⟩
    rcases le_total 0 c with hc | hc <;> rcases le_total 0 s with hs | hs
    · exact ⟨c, s, hu, hc, hs, hin⟩
    · exact ⟨-s, c, by rw [neg_sq, add_comm]; exact hu, by linarith, hc,
        fun a ha => rot _ _ _ (hin a ha)⟩
    · exact ⟨s, -c, by rw [neg_sq, add_comm]; exact hu, hs, by linarith, fun a ha => by
        have := rot _ _ _ (rot _ _ _ (rot _ _ _ (hin a ha)))
        simpa using this⟩
    · exact ⟨-c, -s, by rw [neg_sq, neg_sq]; exact hu, by linarith, by linarith,
        fun a ha => rot _ _ _ (rot _ _ _ (hin a ha))⟩
  rcases le_total s' c' with h | h
  · exact weight_le_octant G z c' s' hu' hs' h F hF hsub hin'
  · -- reflect in the diagonal
    set σ : Pt → Pt := fun a => ⟨a.y, a.x, a.w⟩ with hσ
    have hinj : Function.Injective σ := by
      intro a b e
      cases a; cases b
      simp only [hσ, Pt.mk.injEq] at e ⊢
      exact ⟨e.2.1, e.1, e.2.2⟩
    have hsub' : F.map σ ⊆ pts := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
      exact G.symm a (hsub ha)
    have := weight_le_octant G (z.2, z.1) s' c' (by rw [add_comm]; exact hu') hc' h (F.map σ)
      (hF.map hinj) hsub' (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
        have A := hin' a ha
        have e1 : uc (z.2, z.1) s' c' (pos2 (σ a)) = uc z c' s' (pos2 a) := by
          simp only [uc, pos2, hσ]; ring
        have e2 : vc (z.2, z.1) s' c' (pos2 (σ a)) = -vc z c' s' (pos2 a) := by
          simp only [vc, pos2, hσ]; ring
        exact ⟨e1 ▸ A.1, by rw [e2, abs_neg]; exact A.2⟩)
    simpa [map_map, Function.comp_def, hσ] using this

/-! ### The measure of a certificate -/

open MeasureTheory

/-- The measure of a certificate: mass `w/1000` at each point. -/
noncomputable def certμ (pts : List Pt) : Measure (ℝ × ℝ) :=
  ∑ a ∈ pts.toFinset, ((a.w : ENNReal) / 1000) • Measure.dirac (pos2 a)

theorem certμ_apply (pts : List Pt) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
    [DecidablePred fun a => pos2 a ∈ A] :
    certμ pts A = ((∑ a ∈ pts.toFinset.filter (fun a => pos2 a ∈ A), a.w : ℕ) : ENNReal) / 1000 := by
  rw [certμ, FunLike.coe_sum, Finset.sum_apply, Finset.sum_filter, Nat.cast_sum, div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul, div_eq_mul_inv]
  by_cases h : pos2 a ∈ A <;> simp [h]

theorem openSq_measurable (z : ℝ × ℝ) (c s : ℝ) : MeasurableSet (openSq 1 z c s) := by
  have h1 : Continuous fun p => |uc z c s p| := by unfold uc; fun_prop
  have h2 : Continuous fun p => |vc z c s p| := by unfold vc; fun_prop
  exact ((isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)).measurableSet

theorem certμ_openSq {pts : List Pt} (G : CertOK pts) (z : ℝ × ℝ) (c s : ℝ)
    (hu : c ^ 2 + s ^ 2 = 1) : certμ pts (openSq 1 z c s) ≤ 1 := by
  classical
  rw [certμ_apply _ _ (openSq_measurable z c s)]
  set F := pts.toFinset.filter (fun a => pos2 a ∈ openSq 1 z c s) with hF
  have h := weight_le G z c s hu F.toList F.nodup_toList
    (fun a ha => by
      have := (Finset.mem_filter.1 (Finset.mem_toList.1 ha)).1
      exact List.mem_toFinset.1 this)
    (fun a ha => (Finset.mem_filter.1 (Finset.mem_toList.1 ha)).2)
  rw [Finset.sum_map_toList] at h
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]; exact_mod_cast h

theorem certμ_box {pts : List Pt} (G : CertOK pts) (k : ℕ)
    (hb : ∀ a ∈ pts, a.x ≤ 6 * k ∧ a.y ≤ 6 * k) :
    certμ pts (box k) = ((pts.map Pt.w).sum : ENNReal) / 1000 := by
  classical
  have hm : MeasurableSet (box k) := measurableSet_Icc.prod measurableSet_Icc
  have hall : pts.toFinset.filter (fun a => pos2 a ∈ box k) = pts.toFinset := by
    refine Finset.filter_true_of_mem fun a ha => ?_
    have := hb a (List.mem_toFinset.1 ha)
    have hx : (a.x : ℝ) ≤ 6 * k := by exact_mod_cast this.1
    have hy : (a.y : ℝ) ≤ 6 * k := by exact_mod_cast this.2
    exact ⟨⟨by simp only [pos2]; positivity, by simp only [pos2]; linarith⟩,
      ⟨by simp only [pos2]; positivity, by simp only [pos2]; linarith⟩⟩
  rw [certμ_apply _ _ hm, hall, List.sum_toFinset _ G.nodup]

/-- A certificate of total weight more than `k² + 1` shows `S(k² + 1) = k`. -/
theorem cert_S {pts : List Pt} (G : CertOK pts) (k : ℕ) (hk : 0 < k)
    (hb : ∀ a ∈ pts, a.x ≤ 6 * k ∧ a.y ≤ 6 * k)
    (ht : 1000 * (k * k + 1) < (pts.map Pt.w).sum) :
    IsGreatest {L : ℝ | Covers (k * k + 1) (box L)} k := by
  have htot : ((k * k + 1 : ℕ) : ENNReal) < certμ pts (box k) := by
    rw [certμ_box G k hb, ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num), mul_comm]
    exact_mod_cast ht
  refine ⟨?_, fun L hL => le_of_not_gt fun h =>
    weight_principle (certμ pts) k L (k * k + 1) (by exact_mod_cast hk) h (certμ_openSq G) htot hL⟩
  obtain ⟨P, hP⟩ := covers_grid k hk
  refine ⟨fun i => if h : i.val < k * k then P ⟨i.val, h⟩ else ⟨(0, 0), 1, 0, by norm_num⟩,
    fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hP hp)
  refine Set.mem_iUnion.2 ⟨⟨i.val, by omega⟩, ?_⟩
  have h25 : i.val < k * k := i.isLt
  simpa [h25] using hi

/-! ### The measure and the theorem -/

/-- The measure of the `k = 5` certificate. -/
noncomputable def μ5 : Measure (ℝ × ℝ) := certμ pts

theorem μ5_openSq (z : ℝ × ℝ) (c s : ℝ) (hu : c ^ 2 + s ^ 2 = 1) : μ5 (openSq 1 z c s) ≤ 1 := by
  unfold μ5
  generalize hp : pts = L
  exact certμ_openSq (hp ▸ k5OK) z c s hu

theorem μ5_total : (26 : ENNReal) < μ5 (box 5) := by
  have h := certμ_box k5OK 5 (fun a ha => k5OK.bound a ha)
  rw [μ5, show (box (5 : ℝ)) = box ((5 : ℕ) : ℝ) by norm_num, h, pts_total]
  rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]
  norm_num

/-- **26 closed unit squares cannot cover a square of side greater than 5.** -/
theorem not_covers_26 (L : ℝ) (hL : 5 < L) : ¬ Covers 26 (box L) :=
  weight_principle μ5 5 L 26 (by norm_num) hL μ5_openSq (by exact_mod_cast μ5_total)

/-- The same for a target square in any position. -/
theorem not_covers_26' (L : ℝ) (hL : 5 < L) (w : Placement) :
    ¬ Covers 26 (closedSq L w.z w.c w.s) :=
  fun h => not_covers_26 L hL (covers_box_of_covers_closedSq 26 L w h)

/-- **S(26) = 5**: 26 squares cover side 5, and no larger side. -/
theorem S26 : IsGreatest {L : ℝ | Covers 26 (box L)} 5 := by
  refine ⟨?_, fun L hL => le_of_not_gt fun h => not_covers_26 L h hL⟩
  obtain ⟨P, hP⟩ := covers_grid 5 (by norm_num)
  refine ⟨fun i => if h : i.val < 25 then P ⟨i.val, h⟩ else ⟨(0, 0), 1, 0, by norm_num⟩,
    fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hP (by simpa using hp))
  refine Set.mem_iUnion.2 ⟨⟨i.val, by omega⟩, ?_⟩
  have h25 : i.val < 25 := i.isLt
  simpa [h25] using hi

end SquareCover.K5
