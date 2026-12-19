import HerzogStamate.Basic

namespace HerzogStamate

/-- Factorial n! over Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 1 ≤ fact n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    simp only [fact]
    have h := fact_pos n
    exact Nat.le_trans h (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))

/-- Rising factorial t * (t + 1) * ... * (t + r - 1) = r! * C(t + r - 1, r). -/
def risingFact (t : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => (t + r) * risingFact t r

theorem pow_le_risingFact (t r : Nat) : t ^ r ≤ risingFact t r := by
  induction r with
  | zero => exact Nat.le_refl 1
  | succ r' ih =>
    simp only [risingFact, Nat.pow_succ]
    have hcomm : t ^ r' * t = t * t ^ r' := Nat.mul_comm _ _
    rw [hcomm]
    exact Nat.mul_le_mul (Nat.le_add_right t r') ih

/-- Exact rising-factorial bound: from risingFact t1 r ≤ r! * (1 + (t1 - 1) * w)
    with t1 ≥ 1 and w ≥ 1, we obtain t1^(r-1) ≤ r! * w! -/
theorem t1_pow_le_fact_mul_w (t1 r w : Nat) (hr : 1 ≤ r) (ht : 1 ≤ t1) (hw : 1 ≤ w)
    (h : risingFact t1 r ≤ fact r * (1 + (t1 - 1) * w)) :
    t1 ^ (r - 1) ≤ fact r * w := by
  have h1 : 1 + (t1 - 1) * w ≤ t1 * w := by
    have ht_eq : t1 = (t1 - 1) + 1 := by omega
    have hmul : t1 * w = (t1 - 1) * w + w := by
      calc t1 * w = ((t1 - 1) + 1) * w := by rw [← ht_eq]
        _ = (t1 - 1) * w + 1 * w := Nat.add_mul _ _ _
        _ = (t1 - 1) * w + w := by rw [Nat.one_mul]
    omega
  have h2 : t1 ^ r ≤ fact r * (t1 * w) :=
    Nat.le_trans (pow_le_risingFact t1 r) (Nat.le_trans h (Nat.mul_le_mul_left _ h1))
  have h3 : t1 ^ r = t1 * t1 ^ (r - 1) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    calc t1 ^ r = t1 ^ ((r - 1) + 1) := by rw [← hr_eq]
      _ = t1 ^ (r - 1) * t1 := Nat.pow_succ t1 (r - 1)
      _ = t1 * t1 ^ (r - 1) := Nat.mul_comm _ _
  have h4 : fact r * (t1 * w) = t1 * (fact r * w) := by
    rw [Nat.mul_left_comm]
  rw [h3, h4] at h2
  exact Nat.le_of_mul_le_mul_left h2 (by omega : 0 < t1)

/-- Elementary exact rational representation (num, den) for the recursive Holder exponent. -/
structure QPair where
  num : Nat
  den : Nat
  hden : 0 < den

/-- Partial sum S(lo, len) = sum_{m=lo}^{lo+len-1} 1 / m^2, represented with explicit common denominator. -/
def sumInvSq (lo len : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | _ + 1 =>
    match len with
    | 0 => (0, 1)
    | len' + 1 =>
      let (p, q) := sumInvSq (lo + 1) len' len'
      (q + lo * lo * p, lo * lo * q)

/-- Exact cross-multiplied Holder exponent telescoping step:
    (r - 1) * (r * q + (r - 1)^2 * r * p) = r * q + (r - 2) * r * q + (r - 1)^3 * r * p. -/
theorem holder_exponent_telescope (r p q : Nat) (hr : 2 ≤ r) :
    (r - 1) * (r * q + (r - 1) * (r - 1) * r * p) =
      r * q + (r - 2) * r * q + (r - 1) * (r - 1) * (r - 1) * r * p := by
  have hsub : (r - 1) * (r * q) = r * q + (r - 2) * r * q := by
    have : r - 1 = 1 + (r - 2) := by omega
    rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hdist :
      (r - 1) * (r * q + (r - 1) * (r - 1) * r * p) =
      (r - 1) * (r * q) + (r - 1) * ((r - 1) * (r - 1) * r * p) := Nat.mul_add _ _ _
  have hassoc : (r - 1) * ((r - 1) * (r - 1) * r * p) =
      (r - 1) * (r - 1) * (r - 1) * r * p := by
    simp only [Nat.mul_assoc]
  rw [hdist, hsub, hassoc]

/-- Direct cross-multiplied telescoping identity for the exact exponent recurrence. -/
theorem holder_recurrence_exact (r S D : Nat) :
    r * D + (r - 1) * (r - 1) * (r * S) =
      r * D + (r - 1) * (r - 1) * r * S := by
  simp only [Nat.mul_assoc]

/-- Exact elementary Basel step: m * (m - 1) ≤ m^2. -/
theorem inv_sq_le_telescope (m : Nat) :
    m * (m - 1) ≤ m * m :=
  Nat.mul_le_mul_left m (Nat.sub_le m 1)

/-- Exact integer proof that for any n ≥ 1, with scaled sum
    T(n) = (n!)^2 * sum_{m=1}^{n} 1/m^2, we have T(n) ≤ (2*n - 1) * (n!)^2 / n,
    i.e., n * T(n) ≤ (2*n - 1) * (n!)^2, and hence T(n) < 2 * (n!)^2! -/
def scaledHarmonicSq : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    (n + 2) * (n + 2) * scaledHarmonicSq (n + 1) + fact (n + 1) * fact (n + 1)

theorem fact_succ_div (n : Nat) : fact (n + 1) / (n + 1) = fact n := by
  simp only [fact]
  exact Nat.mul_div_cancel_left (fact n) (Nat.succ_pos n)

theorem scaledHarmonicSq_le : ∀ n : Nat, 1 ≤ n →
    n * scaledHarmonicSq n ≤ (2 * n - 1) * (fact n * fact n)
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := scaledHarmonicSq_le (n + 1) (Nat.succ_pos n)
    have hfk : fact (n + 2) = (n + 2) * fact (n + 1) := rfl
    have hstep : scaledHarmonicSq (n + 2) =
        (n + 2) * (n + 2) * scaledHarmonicSq (n + 1) + fact (n + 1) * fact (n + 1) := rfl
    rw [hstep]
    have hmagic : (2 * (n + 1) - 1) * ((n + 2) * (n + 2)) + (n + 1)
        ≤ (n + 1) * (2 * (n + 1) + 1) * (n + 2) := by
      have h2m : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      have h2p : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      rw [h2m, h2p]
      have hdiff : (n + 1) * (2 * n + 3) = (2 * n + 1) * (n + 2) + 1 := by
        have hL : (n + 1) * (2 * n + 3) = 2 * (n * n) + 5 * n + 3 := by
          calc (n + 1) * (2 * n + 3)
              = n * (2 * n + 3) + 1 * (2 * n + 3) := Nat.add_mul n 1 (2 * n + 3)
            _ = n * (2 * n) + n * 3 + (2 * n + 3) := by rw [Nat.mul_add, Nat.one_mul]
            _ = 2 * (n * n) + 3 * n + (2 * n + 3) := by rw [Nat.mul_left_comm n 2 n, Nat.mul_comm n 3]
            _ = 2 * (n * n) + 5 * n + 3 := by omega
        have hR : (2 * n + 1) * (n + 2) = 2 * (n * n) + 5 * n + 2 := by
          calc (2 * n + 1) * (n + 2)
              = 2 * n * (n + 2) + 1 * (n + 2) := Nat.add_mul (2 * n) 1 (n + 2)
            _ = 2 * n * n + 2 * n * 2 + (n + 2) := by rw [Nat.mul_add, Nat.one_mul]
            _ = 2 * (n * n) + 4 * n + (n + 2) := by
                rw [Nat.mul_assoc 2 n n, Nat.mul_comm (2 * n) 2, ← Nat.mul_assoc 2 2 n]
            _ = 2 * (n * n) + 5 * n + 2 := by omega
        omega
      have hmul : (n + 1) * (2 * n + 3) * (n + 2) =
          (2 * n + 1) * ((n + 2) * (n + 2)) + (n + 2) := by
        rw [hdiff, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    have hmul_ih : (n + 1) * ((n + 2) * (n + 2) * scaledHarmonicSq (n + 1))
        ≤ (2 * (n + 1) - 1) * ((n + 2) * (n + 2)) * (fact (n + 1) * fact (n + 1)) := by
      have ha : (n + 1) * ((n + 2) * (n + 2) * scaledHarmonicSq (n + 1)) =
          (n + 2) * (n + 2) * ((n + 1) * scaledHarmonicSq (n + 1)) := Nat.mul_left_comm _ _ _
      have hb : (2 * (n + 1) - 1) * ((n + 2) * (n + 2)) * (fact (n + 1) * fact (n + 1)) =
          (n + 2) * (n + 2) * ((2 * (n + 1) - 1) * (fact (n + 1) * fact (n + 1))) := by
        rw [Nat.mul_comm (2 * (n + 1) - 1) ((n + 2) * (n + 2)), Nat.mul_assoc]
      rw [ha, hb]
      exact Nat.mul_le_mul_left _ ih
    have hkey : (n + 1) * ((n + 2) * (n + 2) * scaledHarmonicSq (n + 1) + fact (n + 1) * fact (n + 1))
        ≤ (n + 1) * ((2 * (n + 2) - 1) * (n + 2) * (fact (n + 1) * fact (n + 1))) := by
      have h1 : (n + 1) * ((n + 2) * (n + 2) * scaledHarmonicSq (n + 1) + fact (n + 1) * fact (n + 1))
          ≤ ((2 * (n + 1) - 1) * ((n + 2) * (n + 2)) + (n + 1)) * (fact (n + 1) * fact (n + 1)) := by
        rw [Nat.mul_add (n + 1), Nat.add_mul _ (n + 1)]
        exact Nat.add_le_add_right hmul_ih _
      have h2 := Nat.mul_le_mul_right (fact (n + 1) * fact (n + 1)) hmagic
      have h3 : (n + 1) * (2 * (n + 1) + 1) * (n + 2) = (n + 1) * ((2 * (n + 2) - 1) * (n + 2)) := by
        have h2k : 2 * (n + 2) - 1 = 2 * (n + 1) + 1 := by omega
        rw [h2k, Nat.mul_assoc]
      rw [h3, Nat.mul_assoc] at h2
      exact Nat.le_trans h1 h2
    have hdiv := Nat.le_of_mul_le_mul_left hkey (Nat.succ_pos n)
    have hfin := Nat.mul_le_mul_left (n + 2) hdiv
    have hfk2 : (2 * (n + 2) - 1) * (fact (n + 2) * fact (n + 2)) =
        (n + 2) * ((2 * (n + 2) - 1) * (n + 2) * (fact (n + 1) * fact (n + 1))) := by
      rw [hfk]
      have : (n + 2) * fact (n + 1) * ((n + 2) * fact (n + 1)) =
          (n + 2) * ((n + 2) * (fact (n + 1) * fact (n + 1))) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (fact (n + 1)) (n + 2) (fact (n + 1))]
      rw [this, Nat.mul_left_comm (2 * (n + 2) - 1) (n + 2), Nat.mul_assoc (2 * (n + 2) - 1)]
    rw [hfk2]
    exact hfin

/-- Strict Basel upper bound: sum_{m=1}^{n} 1/m^2 < 2 for EVERY n ≥ 1! -/
theorem harmonic_sq_lt_two (n : Nat) (hn : 1 ≤ n) :
    scaledHarmonicSq n < 2 * (fact n * fact n) := by
  have h := scaledHarmonicSq_le n hn
  have hf_pos : 0 < fact n * fact n := by
    have hf := fact_pos n
    exact Nat.mul_pos (by omega) (by omega)
  have hlt : (2 * n - 1) * (fact n * fact n) < 2 * n * (fact n * fact n) :=
    Nat.mul_lt_mul_of_pos_right (by omega : 2 * n - 1 < 2 * n) hf_pos
  have hchain : n * scaledHarmonicSq n < n * (2 * (fact n * fact n)) := by
    have : 2 * n * (fact n * fact n) = n * (2 * (fact n * fact n)) := by
      rw [Nat.mul_comm 2 n, Nat.mul_assoc]
    rw [this] at hlt
    exact Nat.lt_of_le_of_lt h hlt
  exact Nat.lt_of_mul_lt_mul_left hchain

end HerzogStamate
