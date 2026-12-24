import Hypergraph5.Greedy
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Large independent sets in 5-uniform hypergraphs of girth at least 11

`R` is a set of vertices of degree 4, every other vertex has degree 1, every edge has 5
vertices and there is no Berge cycle of length 2 to 10. Then some independent `X ⊆ R` has
`|R| < 8 |X|`. The proof runs the random greedy algorithm and truncates its recursion at depth 5.
-/

namespace Hypergraph.Greedy

open Finset MeasureTheory ProbabilityTheory

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  (inc : I → Finset W)

def NoCycle : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ 10 → ∀ (v : ℕ → W) (e : ℕ → I),
    Set.InjOn v (Set.Iio ℓ) → Set.InjOn e (Set.Iio ℓ) →
    (∀ i < ℓ, v i ∈ inc (e i) ∧ v ((i + 1) % ℓ) ∈ inc (e i)) → False

/-- a non-backtracking walk with `n` steps -/
structure Walk (n : ℕ) (x : ℕ → W) (e : ℕ → I) : Prop where
  left : ∀ i < n, x i ∈ inc (e i)
  right : ∀ i < n, x (i + 1) ∈ inc (e i)
  ne : ∀ i < n, x i ≠ x (i + 1)
  turn : ∀ i, i + 1 < n → e i ≠ e (i + 1)

variable {inc}

theorem Walk.mono {n m : ℕ} {x : ℕ → W} {e : ℕ → I} (h : Walk inc n x e) (hm : m ≤ n) :
    Walk inc m x e :=
  ⟨fun i hi => h.left i (by omega), fun i hi => h.right i (by omega),
    fun i hi => h.ne i (by omega), fun i hi => h.turn i (by omega)⟩

/-- in a hypergraph without short cycles a short non-backtracking walk is a path -/
theorem Walk.path (hg : NoCycle inc) {x : ℕ → W} {e : ℕ → I} :
    ∀ n ≤ 10, Walk inc n x e → Set.InjOn x (Set.Iic n) ∧ Set.InjOn e (Set.Iio n) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    constructor
    · intro a ha b hb _
      simp only [Set.mem_Iic] at ha hb; omega
    · intro a ha
      simp only [Set.mem_Iio] at ha; omega
  | succ n ih =>
    intro hn hw
    obtain ⟨hx, he⟩ := ih (by omega) (hw.mono (by omega))
    have hxnew : ∀ i ≤ n, x i ≠ x (n + 1) := by
      intro i hi heq
      have hin : i ≠ n := fun h => hw.ne n (by omega) (h ▸ heq)
      refine hg (n + 1 - i) (by omega) (by omega) (fun j => x (i + j)) (fun j => e (i + j))
        ?_ ?_ ?_
      · intro a ha b hb hab
        simp only [Set.mem_Iio] at ha hb
        have := hx (show i + a ∈ Set.Iic n by simp only [Set.mem_Iic]; omega)
          (show i + b ∈ Set.Iic n by simp only [Set.mem_Iic]; omega) hab
        omega
      · intro a ha b hb hab
        simp only [Set.mem_Iio] at ha hb
        -- the edges `e i, …, e n` are distinct
        have key : ∀ c < n - i, e (i + c) ≠ e n := by
          intro c hc hce
          have h1 : x n ∈ inc (e (i + c)) := hce ▸ hw.left n (by omega)
          have hlast : i + c ≠ n - 1 := by
            intro h
            have := hw.turn (n - 1) (by omega)
            rw [show n - 1 + 1 = n by omega, ← h] at this
            exact this hce
          -- a cycle closed by `e (i + c)`
          refine hg (n - (i + c)) (by omega) (by omega) (fun j => x (i + c + 1 + j))
            (fun j => if j + 1 < n - (i + c) then e (i + c + 1 + j) else e (i + c)) ?_ ?_ ?_
          · intro a ha b hb hab
            simp only [Set.mem_Iio] at ha hb
            have := hx (show i + c + 1 + a ∈ Set.Iic n by simp only [Set.mem_Iic]; omega)
              (show i + c + 1 + b ∈ Set.Iic n by simp only [Set.mem_Iic]; omega) hab
            omega
          · intro a ha b hb hab
            simp only [Set.mem_Iio] at ha hb
            dsimp only at hab
            have hd : ∀ d, d + 1 < n - (i + c) → e (i + c + 1 + d) ≠ e (i + c) := by
              intro d hd h
              have := he (show i + c + 1 + d ∈ Set.Iio n by simp only [Set.mem_Iio]; omega)
                (show i + c ∈ Set.Iio n by simp only [Set.mem_Iio]; omega) h
              omega
            split_ifs at hab with h1 h2 h2
            · have := he (show i + c + 1 + a ∈ Set.Iio n by simp only [Set.mem_Iio]; omega)
                (show i + c + 1 + b ∈ Set.Iio n by simp only [Set.mem_Iio]; omega) hab
              omega
            · exact absurd hab (hd a h1)
            · exact absurd hab.symm (hd b h2)
            · omega
          · intro j hj
            split_ifs with h
            · rw [Nat.mod_eq_of_lt h]
              exact ⟨hw.left _ (by omega), by
                simpa only [Nat.add_assoc] using hw.right (i + c + 1 + j) (by omega)⟩
            · have hj' : j + 1 = n - (i + c) := by omega
              rw [hj', Nat.mod_self, Nat.add_zero]
              refine ⟨?_, hw.right (i + c) (by omega)⟩
              rw [show i + c + 1 + j = n by omega]
              exact h1
        change e (i + a) = e (i + b) at hab
        by_cases ha' : a = n - i <;> by_cases hb' : b = n - i
        · omega
        · rw [show i + a = n by omega] at hab
          exact absurd hab.symm (key b (by omega))
        · rw [show i + b = n by omega] at hab
          exact absurd hab (key a (by omega))
        · have := he (show i + a ∈ Set.Iio n by simp only [Set.mem_Iio]; omega)
            (show i + b ∈ Set.Iio n by simp only [Set.mem_Iio]; omega) hab
          omega
      · intro j hj
        refine ⟨hw.left (i + j) (by omega), ?_⟩
        rcases eq_or_lt_of_le (show j + 1 ≤ n + 1 - i by omega) with h | h
        · rw [h, Nat.mod_self, Nat.add_zero, heq]
          have := hw.right (i + j) (by omega)
          rwa [show i + j + 1 = n + 1 by omega] at this
        · rw [Nat.mod_eq_of_lt h]
          exact hw.right (i + j) (by omega)
    have henew : ∀ i < n, e i ≠ e n := by
      intro i hi heq
      have h1 : x n ∈ inc (e i) := heq ▸ hw.left n (by omega)
      have hlast : i ≠ n - 1 := by
        intro h
        have := hw.turn (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega, ← h] at this
        exact this heq
      refine hg (n - i) (by omega) (by omega) (fun j => x (i + 1 + j))
        (fun j => if j + 1 < n - i then e (i + 1 + j) else e i) ?_ ?_ ?_
      · intro a ha b hb hab
        simp only [Set.mem_Iio] at ha hb
        have := hx (show i + 1 + a ∈ Set.Iic n by simp only [Set.mem_Iic]; omega)
          (show i + 1 + b ∈ Set.Iic n by simp only [Set.mem_Iic]; omega) hab
        omega
      · intro a ha b hb hab
        simp only [Set.mem_Iio] at ha hb
        dsimp only at hab
        have hd : ∀ d, d + 1 < n - i → e (i + 1 + d) ≠ e i := by
          intro d hd h
          have := he (show i + 1 + d ∈ Set.Iio n by simp only [Set.mem_Iio]; omega)
            (show i ∈ Set.Iio n by simpa using hi) h
          omega
        split_ifs at hab with h2 h3 h3
        · have := he (show i + 1 + a ∈ Set.Iio n by simp only [Set.mem_Iio]; omega)
            (show i + 1 + b ∈ Set.Iio n by simp only [Set.mem_Iio]; omega) hab
          omega
        · exact absurd hab (hd a h2)
        · exact absurd hab.symm (hd b h3)
        · omega
      · intro j hj
        split_ifs with h
        · rw [Nat.mod_eq_of_lt h]
          exact ⟨hw.left _ (by omega), by
            simpa only [Nat.add_assoc] using hw.right (i + 1 + j) (by omega)⟩
        · have hj' : j + 1 = n - i := by omega
          rw [hj', Nat.mod_self, Nat.add_zero]
          refine ⟨?_, hw.right i (by omega)⟩
          rw [show i + 1 + j = n by omega]
          exact h1
    constructor
    · intro a ha b hb hab
      simp only [Set.mem_Iic] at ha hb
      by_cases ha' : a = n + 1 <;> by_cases hb' : b = n + 1
      · omega
      · rw [ha'] at hab
        exact absurd hab.symm (hxnew b (by omega))
      · rw [hb'] at hab
        exact absurd hab (hxnew a (by omega))
      · exact hx (show a ∈ Set.Iic n by simp only [Set.mem_Iic]; omega)
          (show b ∈ Set.Iic n by simp only [Set.mem_Iic]; omega) hab
    · intro a ha b hb hab
      simp only [Set.mem_Iio] at ha hb
      by_cases ha' : a = n <;> by_cases hb' : b = n
      · omega
      · rw [ha'] at hab
        exact absurd hab.symm (henew b (by omega))
      · rw [hb'] at hab
        exact absurd hab (henew a (by omega))
      · exact he (show a ∈ Set.Iio n by simp only [Set.mem_Iio]; omega)
          (show b ∈ Set.Iio n by simp only [Set.mem_Iio]; omega) hab

/-- two short non-backtracking walks with the same ends coincide in their first step -/
theorem Walk.unique (hg : NoCycle inc) :
    ∀ N n m : ℕ, n + m = N → N ≤ 10 → ∀ (x y : ℕ → W) (e f : ℕ → I),
      Walk inc n x e → Walk inc m y f → x 0 = y 0 → x n = y m →
      n = m ∧ (0 < n → x 1 = y 1 ∧ e 0 = f 0) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n m hN h10 x y e f hx hy h0 hend
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rcases Nat.eq_zero_or_pos m with hm | hm
      · exact ⟨hm.symm, fun h => absurd h (lt_irrefl 0)⟩
      · have := (hy.path hg m (by omega)).1 (show 0 ∈ Set.Iic m by simp)
          (show m ∈ Set.Iic m by simp) (h0.symm.trans hend)
        omega
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have := (hx.path hg n (by omega)).1 (show 0 ∈ Set.Iic n by simp)
        (show n ∈ Set.Iic n by simp) (h0.trans hend.symm)
      omega
    -- the walk `x` followed by one step and then `y` backwards
    have glue : ∀ n' m' : ℕ, ∀ (x' y' : ℕ → W) (e' f' : ℕ → I), Walk inc n' x' e' →
        Walk inc m' y' f' → x' 0 = y' 0 → x' n' = y' m' → 0 < n' → n' + m' ≤ 10 →
        (0 < m' → e' (n' - 1) ≠ f' (m' - 1)) → False := by
      intro n' m' x' y' e' f' hx' hy' h0' hend' hn' hle hturn
      set z : ℕ → W := fun i => if i ≤ n' then x' i else y' (n' + m' - i) with hz
      set g : ℕ → I := fun i => if i < n' then e' i else f' (n' + m' - 1 - i) with hgdef
      have hz1 : ∀ i ≤ n', z i = x' i := fun i hi => by simp [hz, hi]
      have hz2 : ∀ i, n' ≤ i → z i = y' (n' + m' - i) := fun i hi => by
        rcases eq_or_lt_of_le hi with h | h
        · subst h; rw [hz1 _ le_rfl, hend']; congr 1; omega
        · simp [hz, show ¬ i ≤ n' by omega]
      have hw : Walk inc (n' + m') z g := by
        refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
        · by_cases h : i < n'
          · rw [hz1 i h.le]; simp only [hgdef, if_pos h]; exact hx'.left i h
          · rw [hz2 i (by omega)]; simp only [hgdef, if_neg h]
            rw [show n' + m' - i = (n' + m' - 1 - i) + 1 by omega]
            exact hy'.right _ (by omega)
        · by_cases h : i < n'
          · rw [hz1 (i + 1) h]; simp only [hgdef, if_pos h]; exact hx'.right i h
          · rw [hz2 (i + 1) (by omega)]; simp only [hgdef, if_neg h]
            rw [show n' + m' - (i + 1) = n' + m' - 1 - i by omega]
            exact hy'.left _ (by omega)
        · by_cases h : i < n'
          · rw [hz1 i h.le, hz1 (i + 1) h]; exact hx'.ne i h
          · rw [hz2 i (by omega), hz2 (i + 1) (by omega),
              show n' + m' - i = (n' + m' - 1 - i) + 1 by omega,
              show n' + m' - (i + 1) = n' + m' - 1 - i by omega]
            exact (hy'.ne _ (by omega)).symm
        · by_cases h : i + 1 < n'
          · simp only [hgdef, if_pos h, if_pos (show i < n' by omega)]; exact hx'.turn i h
          · by_cases h' : i < n'
            · simp only [hgdef, if_neg h, if_pos h']
              have hm' : 0 < m' := by omega
              rw [show i = n' - 1 by omega, show n' + m' - 1 - (n' - 1 + 1) = m' - 1 by omega]
              exact hturn hm'
            · simp only [hgdef, if_neg h', if_neg (show ¬ i + 1 < n' by omega)]
              have := hy'.turn (n' + m' - 1 - (i + 1)) (by omega)
              rw [show n' + m' - 1 - (i + 1) + 1 = n' + m' - 1 - i by omega] at this
              exact this.symm
      have hclosed : z 0 = z (n' + m') := by
        rw [hz1 0 (Nat.zero_le _), hz2 (n' + m') (by omega), Nat.sub_self, h0']
      have := (hw.path hg _ hle).1 (show 0 ∈ Set.Iic (n' + m') by simp)
        (show n' + m' ∈ Set.Iic (n' + m') by simp) hclosed
      omega
    by_cases hlast : e (n - 1) = f (m - 1)
    swap
    · exact (glue n m x y e f hx hy h0 hend hn (by omega) fun _ => hlast).elim
    have hxn : x (n - 1) ∈ inc (e (n - 1)) := hx.left _ (by omega)
    have hym : y (m - 1) ∈ inc (e (n - 1)) := hlast ▸ hy.left _ (by omega)
    by_cases hpred : x (n - 1) = y (m - 1)
    · have := ih (n - 1 + (m - 1)) (by omega) (n - 1) (m - 1) rfl (by omega) x y e f
        (hx.mono (by omega)) (hy.mono (by omega)) h0 hpred
      obtain ⟨hnm, hfirst⟩ := this
      have hnm' : n = m := by omega
      refine ⟨hnm', fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos (n - 1) with h1 | h1
      · have h2 : n = 1 := by omega
        have h3 : m = 1 := by omega
        subst h2 h3
        exact ⟨hend, hlast⟩
      · exact hfirst h1
    · -- the two predecessors are different points of the same edge
      set x' : ℕ → W := fun i => if i < n then x i else y (m - 1) with hx'
      set e' : ℕ → I := fun i => e i with he'
      have hw : Walk inc n x' e' := by
        refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, hx.turn⟩
        · simp only [hx', if_pos hi]; exact hx.left i hi
        · by_cases h : i + 1 < n
          · simp only [hx', if_pos h]; exact hx.right i hi
          · simp only [hx', if_neg h]
            rw [show e' i = e (n - 1) by simp only [he']; congr 1; omega]
            exact hym
        · by_cases h : i + 1 < n
          · simp only [hx', if_pos h, if_pos hi]; exact hx.ne i hi
          · simp only [hx', if_neg h, if_pos hi]
            rwa [show i = n - 1 by omega]
      refine (glue n (m - 1) x' y e' f hw (hy.mono (by omega)) ?_ ?_ hn (by omega) ?_).elim
      · simp only [hx', if_pos hn]; exact h0
      · simp only [hx', lt_irrefl, if_false]
      · intro hm1
        have := hy.turn (m - 1 - 1) (by omega)
        rw [show m - 1 - 1 + 1 = m - 1 by omega] at this
        change e (n - 1) ≠ f (m - 1 - 1)
        rw [hlast]
        exact this.symm

/-! ## The truncated greedy events -/

variable (inc)

/-- the children `(f, u)` of the vertex `w` entered through `g` -/
def children (w : W) (g : Option I) : Finset (I × W) :=
  Finset.univ.filter fun p => w ∈ inc p.1 ∧ some p.1 ≠ g ∧ p.2 ∈ inc p.1 ∧ p.2 ≠ w

/-- the vertices on which the depth `k` event at `w` depends -/
def supp : ℕ → W → Option I → Finset W
  | 0, w, _ => {w}
  | k + 1, w, g => insert w ((children inc w g).biUnion fun p => supp k p.2 (some p.1))

variable {inc}

theorem mem_children {w : W} {g : Option I} {p : I × W} :
    p ∈ children inc w g ↔ w ∈ inc p.1 ∧ some p.1 ≠ g ∧ p.2 ∈ inc p.1 ∧ p.2 ≠ w := by
  simp [children]

theorem walk_of_mem_supp [Nonempty I] : ∀ (k : ℕ) (w : W) (g : Option I) (z : W), z ∈ supp inc k w g →
    ∃ n ≤ k, ∃ (x : ℕ → W) (e : ℕ → I), Walk inc n x e ∧ x 0 = w ∧ x n = z ∧
      (0 < n → some (e 0) ≠ g) := by
  intro k
  induction k with
  | zero =>
    intro w g z hz
    rw [supp, mem_singleton] at hz
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨0, le_rfl, fun _ => w, fun _ => i, ⟨by simp, by simp, by simp, by simp⟩, rfl, hz.symm,
      by simp⟩
  | succ k ih =>
    intro w g z hz
    rw [supp, mem_insert, mem_biUnion] at hz
    rcases hz with hz | ⟨p, hp, hz⟩
    · obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨0, Nat.zero_le _, fun _ => w, fun _ => i, ⟨by simp, by simp, by simp, by simp⟩, rfl,
        hz.symm, by simp⟩
    · obtain ⟨n, hn, x, e, hw, h0, hend, hfirst⟩ := ih p.2 (some p.1) z hz
      obtain ⟨hw1, hg, hw2, hne⟩ := mem_children.1 hp
      refine ⟨n + 1, by omega, fun i => Nat.casesOn i w x, fun i => Nat.casesOn i p.1 e, ?_, rfl,
        hend, fun _ => hg⟩
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => exact hw1
        | succ j => exact hw.left j (by omega)
      · cases i with
        | zero => show x 0 ∈ inc p.1; rw [h0]; exact hw2
        | succ j => exact hw.right j (by omega)
      · cases i with
        | zero => show w ≠ x 0; rw [h0]; exact hne.symm
        | succ j => exact hw.ne j (by omega)
      · cases i with
        | zero =>
          show p.1 ≠ e 0
          intro h
          exact hfirst (by omega) (by rw [h])
        | succ j => exact hw.turn j (by omega)


theorem supp_disjoint (hg : NoCycle inc) [Nonempty I] {k : ℕ} (hk : k ≤ 4) {w : W} {g : Option I}
    {p q : I × W} (hp : p ∈ children inc w g) (hq : q ∈ children inc w g) (hpq : p ≠ q) :
    Disjoint (supp inc k p.2 (some p.1)) (supp inc k q.2 (some q.1)) := by
  rw [disjoint_left]
  intro z hzp hzq
  have ext : ∀ p ∈ children inc w g, z ∈ supp inc k p.2 (some p.1) →
      ∃ n ≤ 5, 0 < n ∧ ∃ (x : ℕ → W) (e : ℕ → I), Walk inc n x e ∧ x 0 = w ∧ x n = z ∧
        x 1 = p.2 ∧ e 0 = p.1 := by
    intro p hp hz
    obtain ⟨n, hn, x, e, hw, h0, hend, hfirst⟩ := walk_of_mem_supp k p.2 (some p.1) z hz
    obtain ⟨hw1, -, hw2, hne⟩ := mem_children.1 hp
    refine ⟨n + 1, by omega, by omega, fun i => Nat.casesOn i w x, fun i => Nat.casesOn i p.1 e,
      ?_, rfl, hend, h0, rfl⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => exact hw1
      | succ j => exact hw.left j (by omega)
    · cases i with
      | zero => show x 0 ∈ inc p.1; rw [h0]; exact hw2
      | succ j => exact hw.right j (by omega)
    · cases i with
      | zero => show w ≠ x 0; rw [h0]; exact hne.symm
      | succ j => exact hw.ne j (by omega)
    · cases i with
      | zero =>
        show p.1 ≠ e 0
        intro h
        exact hfirst (by omega) (by rw [h])
      | succ j => exact hw.turn j (by omega)
  obtain ⟨n, hn, hn0, x, e, hx, x0, xn, x1, ex⟩ := ext p hp hzp
  obtain ⟨m, hm, -, y, f, hy, y0, ym, y1, fy⟩ := ext q hq hzq
  have := (Walk.unique hg _ n m rfl (by omega) x y e f hx hy (x0.trans y0.symm)
    (xn.trans ym.symm)).2 hn0
  exact hpq (Prod.ext (ex.symm.trans (this.2.trans fy)) (x1.symm.trans (this.1.trans y1)))

theorem not_mem_supp (hg : NoCycle inc) [Nonempty I] {k : ℕ} (hk : k ≤ 4) {w : W} {g : Option I}
    {p : I × W} (hp : p ∈ children inc w g) : w ∉ supp inc k p.2 (some p.1) := by
  intro hz
  obtain ⟨n, hn, x, e, hw, h0, hend, hfirst⟩ := walk_of_mem_supp k p.2 (some p.1) w hz
  obtain ⟨hw1, -, hw2, hne⟩ := mem_children.1 hp
  have hw' : Walk inc (n + 1) (fun i => Nat.casesOn i w x) (fun i => Nat.casesOn i p.1 e) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => exact hw1
      | succ j => exact hw.left j (by omega)
    · cases i with
      | zero => show x 0 ∈ inc p.1; rw [h0]; exact hw2
      | succ j => exact hw.right j (by omega)
    · cases i with
      | zero => show w ≠ x 0; rw [h0]; exact hne.symm
      | succ j => exact hw.ne j (by omega)
    · cases i with
      | zero =>
        show p.1 ≠ e 0
        intro h
        exact hfirst (by omega) (by rw [h])
      | succ j => exact hw.turn j (by omega)
  have := (hw'.path hg _ (by omega)).1 (show 0 ∈ Set.Iic (n + 1) by simp)
    (show n + 1 ∈ Set.Iic (n + 1) by simp) (show w = x n from hend.symm)
  omega

/-! ## The events -/

variable (inc) (R : Finset W)

/-- a vertex outside `R` survives its coin with probability `r 4 s ^ 12` -/
def ok (ω : W × Fin 2 → ℝ) (w : W) : Prop := w ∈ R ∨ ω (w, 1) < r 4 (ω (w, 0)) ^ 12

def Ev (ω : W × Fin 2 → ℝ) : ℕ → W → Option I → Prop
  | 0, w, _ => ok R ω w
  | k + 1, w, g => ok R ω w ∧ ∀ p ∈ children inc w g, ω (p.2, 0) ≤ ω (w, 0) → ¬ Ev ω k p.2 (some p.1)

def Adj (u w : W) : Prop := u ≠ w ∧ ∃ e, u ∈ inc e ∧ w ∈ inc e

variable {inc R}

theorem exists_greedy (ω : W × Fin 2 → ℝ) (hinj : Function.Injective fun w => ω (w, 0)) :
    ∃ X : Finset W, ∀ w, w ∈ X ↔
      ok R ω w ∧ ∀ u, Adj inc u w → ω (u, 0) < ω (w, 0) → u ∉ X := by
  classical
  have main : ∀ s : Finset W, ∃ X ⊆ s, ∀ w ∈ s, (w ∈ X ↔
      ok R ω w ∧ ∀ u ∈ s, Adj inc u w → ω (u, 0) < ω (w, 0) → u ∉ X) := by
    intro s
    induction s using Finset.induction_on_max_value (fun w => ω (w, 0)) with
    | empty => exact ⟨∅, Finset.Subset.refl _, by simp⟩
    | insert a s ha hmax ih =>
      obtain ⟨X, hXs, hX⟩ := ih
      set c : Prop := ok R ω a ∧ ∀ u ∈ s, Adj inc u a → ω (u, 0) < ω (a, 0) → u ∉ X with hc
      set Y := if c then insert a X else X with hY
      have haX : a ∉ X := fun h => ha (hXs h)
      have hYX : ∀ u, u ≠ a → (u ∈ Y ↔ u ∈ X) := by
        intro u hu; rw [hY]; split_ifs <;> simp [hu]
      have haY : a ∈ Y ↔ c := by
        rw [hY]; split_ifs with h <;> simp [h, haX]
      refine ⟨Y, ?_, fun w hw => ?_⟩
      · intro u hu
        by_cases h : u = a
        · exact h ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (hXs ((hYX u h).1 hu))
      · rcases mem_insert.1 hw with h | h
        · subst h
          rw [haY, hc]
          refine and_congr_right fun _ => ⟨fun H u hu hadj hlt => ?_, fun H u hu hadj hlt => ?_⟩
          · rcases mem_insert.1 hu with h | h
            · exact absurd h hadj.1
            · rw [hYX u hadj.1]; exact H u h hadj hlt
          · have := H u (mem_insert_of_mem hu) hadj hlt
            rwa [hYX u hadj.1] at this
        · have hwa : w ≠ a := fun e => ha (e ▸ h)
          rw [hYX w hwa, hX w h]
          have hlt' : ω (w, 0) ≤ ω (a, 0) := hmax w h
          refine and_congr_right fun _ => ⟨fun H u hu hadj hlt => ?_, fun H u hu hadj hlt => ?_⟩
          · rcases mem_insert.1 hu with e | hu
            · subst e; exact absurd (hlt.trans_le hlt') (lt_irrefl _)
            · rw [hYX u (fun e => ha (e ▸ hu))]; exact H u hu hadj hlt
          · have := H u (mem_insert_of_mem hu) hadj hlt
            rwa [hYX u (fun e => ha (e ▸ hu))] at this
  obtain ⟨X, -, hX⟩ := main Finset.univ
  exact ⟨X, fun w => by simpa using hX w (mem_univ _)⟩

/-- odd depths give lower bounds for the greedy set, even depths upper bounds -/
theorem parity (ω : W × Fin 2 → ℝ) (hinj : Function.Injective fun w => ω (w, 0)) (X : Finset W)
    (hX : ∀ w, w ∈ X ↔ ok R ω w ∧ ∀ u, Adj inc u w → ω (u, 0) < ω (w, 0) → u ∉ X) :
    ∀ k (w : W) (g : Option I), (∀ e, g = some e → w ∈ inc e) →
      (Even k → w ∈ X → Ev inc R ω k w g) ∧
      (Odd k → Ev inc R ω k w g →
        (∀ e, g = some e → ∀ z ∈ inc e, z ≠ w → ω (z, 0) < ω (w, 0) → z ∉ X) → w ∈ X) := by
  intro k
  induction k with
  | zero =>
    intro w g _
    exact ⟨fun _ h => ((hX w).1 h).1, fun h => absurd h (by decide)⟩
  | succ k ih =>
    intro w g hwg
    refine ⟨fun hk hw => ?_, fun hk hev hside => ?_⟩
    · have hk' : Odd k := by rcases Nat.even_add_one.1 hk with h; exact Nat.not_even_iff_odd.1 h
      refine ⟨((hX w).1 hw).1, fun p hp hle hev => ?_⟩
      obtain ⟨hw1, -, hu, hne⟩ := mem_children.1 hp
      have hlt : ω (p.2, 0) < ω (w, 0) := lt_of_le_of_ne hle fun h => hne (hinj h)
      have huX : p.2 ∈ X := by
        refine (ih p.2 (some p.1) fun e he => Option.some.inj he ▸ hu).2 hk' hev ?_
        intro e he z hz hzu hzlt
        obtain rfl := Option.some.inj he
        have hzw : z ≠ w := fun h => absurd (h ▸ hzlt) (not_lt.2 hlt.le)
        exact ((hX w).1 hw).2 z ⟨hzw, p.1, hz, hw1⟩ (hzlt.trans hlt)
      exact ((hX w).1 hw).2 p.2 ⟨hne, p.1, hu, hw1⟩ hlt huX
    · have hk' : Even k := by
        rcases Nat.even_or_odd k with h | h
        · exact h
        · exact absurd h.add_one (Nat.not_even_iff_odd.2 hk)
      refine (hX w).2 ⟨hev.1, fun u hadj hlt huX => ?_⟩
      obtain ⟨hne, e, hu, hwe⟩ := hadj
      by_cases hge : g = some e
      · exact hside e hge u hu hne hlt huX
      · have hp : (e, u) ∈ children inc w g :=
          mem_children.2 ⟨hwe, fun h => hge h.symm, hu, hne⟩
        exact hev.2 (e, u) hp hlt.le
          ((ih u (some e) fun e' he => Option.some.inj he ▸ hu).1 hk' huX)

end Hypergraph.Greedy
