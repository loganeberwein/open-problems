/-! Near-rectangles with any number k = K+1 of rows (paper, Sections 3.13 and 3.14).
    Written for Lean 4.37.1, core library only (no Mathlib import).
    Contents: the uniform three-row identity; the telescoping identities behind the corner theorems for (a,b^K), every K;
    the monotonicity of the coefficient ratios, every K; the counting inequality for (a^K,b), row K. -/
namespace NearRectangles

/-! ### (a,a,b), corner in row 2: one identity for all t < 0 -/
def G (l1 l2 l3 m : Int) : Int :=
  ((l1-1+2)*(l1-1+3))*(((m+2-1)*(l2-2+3))*((m+3-1)*(m+3-2)) - ((m+2-1)*(m+2-2))*((m+3-1)*(l3-3+3)))
  - ((m+1-1)*(l1-1+3))*(((l2-2+2)*(l2-2+3))*((m+3-1)*(m+3-2)) - ((m+2-1)*(m+2-2))*((l3-3+2)*(l3-3+3)))
  + ((m+1-1)*(m+1-2))*(((l2-2+2)*(l2-2+3))*((m+3-1)*(l3-3+3)) - ((m+2-1)*(l2-2+3))*((l3-3+2)*(l3-3+3)))
def P (c m : Int) : Int := (m+c+1)*(m+c+1)*(m+c+2)
/-- the product with elements 0, 1, c+1 -/
def E0 (c m : Int) : Int := (m+c+1)*m*(m+1)

theorem aab_row2 (a b s m : Int) (h : a = b + s) :
    2*(a-2)*(a-1) * ((a+1) * (G a (a-1) b m * ((m+a)*(m+b)))) =
      2*(a-2)*(a-1) * (G a a b m * ((m+a)*(m+a)*(m+b)))
      - (b*b*s-b*b+b*s*s+b*s-2*b+2*s*s-6*s+4) * (G a a b (m-1) * (m*(m+1)*(m+2)))
      - 2*b*(s-1)*(3*b+s-2) * (P a (m-1) * (m*(m+1)*(m+2)))
      - 12*b*(b-1) * (E0 a m * ((m+a)*(m+a)*(m+b)))
      + b*(a*s*(s*s-1)) * (E0 a (m-1) * (m*(m+1)*(m+2))) := by
  subst h; simp only [G, P, E0]; grind

/-! ### The chain f_0, ..., f_K -/
/-- (x+1)(x+2)...(x+n) -/
def up (x : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => up x n * (x + (n+1 : Nat))
theorem up_shift (x : Rat) : ∀ n, up x (n+1) = (x+1) * up (x+1) n
  | 0 => by simp [up]
  | n+1 => by
      have h := up_shift x n
      rw [up, h, up]; push_cast; grind
/-- elements 1..j and b+j+1..b+K -/
def f (b m : Rat) (K j : Nat) : Rat := up m j * up (m+b+j) (K-j)
theorem f_step (b m : Rat) {K j : Nat} (h : j < K) :
    f b m K j * (m + j + 1) = (m + b + j + 1) * f b m K (j+1) := by
  obtain ⟨r, rfl⟩ : ∃ r, K = j + 1 + r := ⟨K - (j+1), by omega⟩
  have e1 : j + 1 + r - j = r + 1 := by omega
  have e2 : j + 1 + r - (j+1) = r := by omega
  unfold f; rw [e1, e2, up_shift, up]
  have : m + b + (j:Rat) + 1 = m + b + ((j+1 : Nat) : Rat) := by push_cast; grind
  rw [this]; push_cast; grind

def sum (g : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sum g n + g n

/-- (a,b^K), corner in row 1.  If (a-1-j) y_j = u_j - (b-1) (y_0+..+y_(j-1)) for j < K and
    a y_K = u_K - (b+K)(y_0+..+y_(K-1)), then sum u_j f_j = (m+a) sum y_j f_j - (sum y_j) m f_K. -/
theorem row1_partial (a b m : Rat) (K : Nat) (u y : Nat → Rat)
    (hy : ∀ j, j < K → (a-1-j) * y j = u j - (b-1) * sum y j) :
    ∀ J, J ≤ K → sum (fun j => ((m+a) * y j - u j) * f b m K j) J = sum y J * ((m+b+J) * f b m K J)
  | 0, _ => by simp [sum]
  | J+1, hJ => by
      have ih := row1_partial a b m K u y hy J (by omega)
      have h1 := hy J (by omega)
      have h2 := f_step b m (K := K) (j := J) (by omega)
      simp only [sum]; rw [ih]
      have h3 : (m + b + ((J+1 : Nat) : Rat)) * f b m K (J+1) = f b m K J * (m + J + 1) := by rw [h2]; push_cast; grind
      rw [h3]
      have h4 : u J = (a-1-J) * y J + (b-1) * sum y J := by grind
      rw [h4]; grind
theorem row1_identity (a b m : Rat) (K : Nat) (u y : Nat → Rat)
    (hy : ∀ j, j < K → (a-1-j) * y j = u j - (b-1) * sum y j)
    (hK : a * y K = u K - (b+K) * sum y K) :
    sum (fun j => ((m+a) * y j - u j) * f b m K j) (K+1) = sum y (K+1) * (m * f b m K K) := by
  have h := row1_partial a b m K u y hy K (Nat.le_refl K)
  have h4 : u K = a * y K + (b+K) * sum y K := by grind
  simp only [sum]; rw [h, h4]; grind

/-- (a,b^K), corner in the last row.  psi_i has the elements 2..i+1 and b+i+2..b+K, so f_0 = (m+b+1) psi_0, f_(i+1) = (m+1) psi_i. -/
theorem last_identity (a b m : Rat) (K : Nat) (t E k psi : Nat → Rat)
    (hpsi : ∀ i, i + 1 < K → (m+i+2) * psi i = (m+b+i+2) * psi (i+1))
    (hk : ∀ i, i < K → (b+i) * k i = a * t i + (i+1) * k (i+1)) (hkK : k K = 0)
    (hE0 : E 0 = k 0) (hE : ∀ i, i < K → E (i+1) = t i - k i + k (i+1)) :
    ∀ J, J < K → E 0 * ((m+b+1) * psi 0) + sum (fun i => (E (i+1) * (m+1) - t i * (m+a+1)) * psi i) J
      = k J * ((m+b+J+1) * psi J)
  | 0, _ => by simp [sum, hE0]; grind
  | J+1, hJ => by
      have ih := last_identity a b m K t E k psi hpsi hk hkK hE0 hE J (by omega)
      have h1 := hpsi J (by omega); have h2 := hk J (by omega); have h3 := hE J (by omega)
      simp only [sum]; rw [← Rat.add_assoc, ih, h3]
      have h5 : (m + b + ((J+1 : Nat) : Rat) + 1) * psi (J+1) = (m+J+2) * psi J := by rw [h1]; push_cast; grind
      rw [h5]
      have h6 : a * t J = (b+J) * k J - (J+1) * k (J+1) := by grind
      grind
theorem last_identity_full (a b m : Rat) (n : Nat) (t E k psi : Nat → Rat)
    (hpsi : ∀ i, i + 1 < n+1 → (m+i+2) * psi i = (m+b+i+2) * psi (i+1))
    (hk : ∀ i, i < n+1 → (b+i) * k i = a * t i + (i+1) * k (i+1)) (hkK : k (n+1) = 0)
    (hE0 : E 0 = k 0) (hE : ∀ i, i < n+1 → E (i+1) = t i - k i + k (i+1)) :
    E 0 * ((m+b+1) * psi 0) + sum (fun i => E (i+1) * ((m+1) * psi i)) (n+1)
      = (m+a+1) * sum (fun i => t i * psi i) (n+1) := by
  have h := last_identity a b m (n+1) t E k psi hpsi hk hkK hE0 hE n (by omega)
  have h2 := hk n (by omega); have h3 := hE n (by omega)
  have split : ∀ N, sum (fun i => (E (i+1) * (m+1) - t i * (m+a+1)) * psi i) N
      = sum (fun i => E (i+1) * ((m+1) * psi i)) N - (m+a+1) * sum (fun i => t i * psi i) N := by
    intro N; induction N with
    | zero => simp [sum]; grind
    | succ N ih => simp only [sum]; rw [ih]; grind
  rw [split] at h
  simp only [sum]; rw [hkK] at h2 h3
  have h6 : a * t n = (b+n) * k n := by grind
  rw [h3]; grind

/-- (a^K,b), corner in row K: phi_i has the elements 1..i and a+i+2..a+K, so f_i = (n+a+i+1) phi_i and f_(i+1) = (n+i+1) phi_i.
    Used with c = K and c = b. -/
theorem chain_split (a n c i phi f0 f1 : Rat) (h0 : f0 = (n+a+i+1) * phi) (h1 : f1 = (n+i+1) * phi) :
    a * ((n+c+1) * phi) = (a-c+i) * f1 + (c-i) * f0 := by subst h0; subst h1; grind
/-- n phi in the chain: the products with an element 0 -/
theorem zero_split (a n i phi f0 f1 : Rat) (h0 : f0 = (n+a+i+1) * phi) (h1 : f1 = (n+i+1) * phi) :
    a * (n * phi) = (a+i+1) * f1 - (i+1) * f0 := by subst h0; subst h1; grind

/-! ### Monotonicity -/
/-- increasing recursion (row 1): v_(j+1) r_j = q + p_j v_j with p increasing, r decreasing and positive -/
theorem mono_up (K : Nat) (v p r : Nat → Rat) (q : Rat) (hq : 0 ≤ q)
    (hr : ∀ j, j < K → 0 < r j) (hrd : ∀ j, j + 1 < K → r (j+1) ≤ r j)
    (hp : ∀ j, j < K → 0 ≤ p j) (hpi : ∀ j, j + 1 < K → p j ≤ p (j+1))
    (h0 : 0 ≤ v 0) (h1 : v 0 ≤ v 1) (hv : ∀ j, j < K → v (j+1) * r j = q + p j * v j) :
    ∀ j, j < K → 0 ≤ v j ∧ v j ≤ v (j+1)
  | 0, _ => ⟨h0, h1⟩
  | j+1, hj => by
      have ⟨a1, a2⟩ := mono_up K v p r q hq hr hrd hp hpi h0 h1 hv j (by omega)
      have pos : 0 ≤ v (j+1) := Rat.le_trans a1 a2
      refine ⟨pos, ?_⟩
      have e1 := hv j (by omega); have e2 := hv (j+1) hj
      have s1 : p j * v j ≤ p (j+1) * v (j+1) :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_left a2 (hp j (by omega))) (Rat.mul_le_mul_of_nonneg_right (hpi j hj) pos)
      have s2 : v (j+1) * r (j+1) ≤ v (j+1) * r j := Rat.mul_le_mul_of_nonneg_left (hrd j hj) pos
      have s3 : v (j+1) * r (j+1) ≤ v (j+1+1) * r (j+1) := by grind
      exact Rat.le_of_mul_le_mul_right s3 (hr (j+1) hj)

/-- the recursion of the last corner, read downwards with x_i = eps_(K-i): x_(i+1) r_i = p_i x_i + q_i, all data increasing except r -/
theorem mono_down (K : Nat) (x p q r : Nat → Rat)
    (hr : ∀ j, j < K → 0 < r j) (hrd : ∀ j, j + 1 < K → r (j+1) ≤ r j)
    (hp : ∀ j, j < K → 0 ≤ p j) (hpi : ∀ j, j + 1 < K → p j ≤ p (j+1)) (hqi : ∀ j, j + 1 < K → q j ≤ q (j+1))
    (h0 : 0 ≤ x 0) (h1 : x 0 ≤ x 1) (hx : ∀ j, j < K → x (j+1) * r j = p j * x j + q j) :
    ∀ j, j < K → 0 ≤ x j ∧ x j ≤ x (j+1)
  | 0, _ => ⟨h0, h1⟩
  | j+1, hj => by
      have ⟨a1, a2⟩ := mono_down K x p q r hr hrd hp hpi hqi h0 h1 hx j (by omega)
      have pos : 0 ≤ x (j+1) := Rat.le_trans a1 a2
      refine ⟨pos, ?_⟩
      have e1 := hx j (by omega); have e2 := hx (j+1) hj; have e3 := hqi j hj
      have s1 : p j * x j ≤ p (j+1) * x (j+1) :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_left a2 (hp j (by omega))) (Rat.mul_le_mul_of_nonneg_right (hpi j hj) pos)
      have s2 : x (j+1) * r (j+1) ≤ x (j+1) * r j := Rat.mul_le_mul_of_nonneg_left (hrd j hj) pos
      have s3 : x (j+1) * r (j+1) ≤ x (j+1+1) * r (j+1) := by grind
      exact Rat.le_of_mul_le_mul_right s3 (hr (j+1) hj)

/-- (a^K,b), corner in row K, b < j: the inequality between consecutive hypergeometric weights -/
theorem weight_ineq (K j b N : Nat) (h1 : b < j) (h2 : j < K) (h3 : N + 1 ≤ b) (h4 : b ≤ K - j + N) :
    (j - b) * (K - j + N + 1 - b) ≤ (j - 1 - N) * (K - j) :=
  Nat.mul_le_mul (by omega) (by omega)
end NearRectangles
