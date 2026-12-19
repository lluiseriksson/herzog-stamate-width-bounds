namespace HerzogStamate

/-- Binomial coefficient C(n, k) over Nat. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Triangular number T(m) = m * (m + 1) / 2. -/
def tri (m : Nat) : Nat := m * (m + 1) / 2

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have hk : n < k := Nat.lt_of_succ_lt_succ h
    rw [binom_succ_succ, binom_eq_zero_of_lt hk, binom_eq_zero_of_lt (Nat.lt_trans hk (Nat.lt_succ_self k))]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [binom_succ_succ, binom_self n, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem binom_one : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
    rw [binom_succ_succ, binom_zero_right, binom_one n]
    omega

theorem two_mul_binom_two : ∀ n : Nat, 2 * binom n 2 = n * (n - 1)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih := two_mul_binom_two (n + 1)
    rw [binom_succ_succ, binom_one]
    have hmul : (n + 2) * (n + 1) = 2 * (n + 1) + (n + 1) * n := by
      have : n + 2 = 2 + n := by omega
      rw [this, Nat.add_mul, Nat.mul_comm n (n + 1)]
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    simp only [Nat.add_sub_cancel] at ih
    rw [Nat.mul_add, ih, hmul]

theorem two_mul_tri (m : Nat) : 2 * tri m = m * (m + 1) := by
  unfold tri
  have hev : 2 ∣ m * (m + 1) := by
    by_cases h : m % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero h with ⟨q, hq⟩
      exact ⟨q * (m + 1), by rw [hq]; simp [Nat.mul_assoc]⟩
    · have h1 : (m + 1) % 2 = 0 := by omega
      rcases Nat.dvd_of_mod_eq_zero h1 with ⟨q, hq⟩
      exact ⟨m * q, by rw [hq]; simp [Nat.mul_left_comm]⟩
  exact Nat.mul_div_cancel' hev

/-- Sum of `f` over `lo, lo+1, ..., lo+len-1`. -/
def sumRange (lo len : Nat) (f : Nat → Nat) : Nat :=
  match len with
  | 0 => 0
  | len' + 1 => f lo + sumRange (lo + 1) len' f

theorem sumRange_add_le (lo len : Nat) (f g : Nat → Nat)
    (h : ∀ k, lo ≤ k → k < lo + len → f k ≤ g k) :
    sumRange lo len f ≤ sumRange lo len g := by
  induction len generalizing lo with
  | zero => exact Nat.le_refl 0
  | succ len' ih =>
    simp only [sumRange]
    have h0 : f lo ≤ g lo := h lo (Nat.le_refl lo) (by omega)
    have hrest : sumRange (lo + 1) len' f ≤ sumRange (lo + 1) len' g :=
      ih (lo + 1) (fun k hk1 hk2 => h k (by omega) (by omega))
    exact Nat.add_le_add h0 hrest

theorem sumRange_mul_const (lo len c : Nat) (f : Nat → Nat) :
    sumRange lo len (fun k => f k * c) = sumRange lo len f * c := by
  induction len generalizing lo with
  | zero => simp [sumRange]
  | succ len' ih =>
    simp only [sumRange, ih (lo + 1), Nat.add_mul]

/-- Hockey-stick identity: sum_{k=0}^{m} C(k, j) = C(m+1, j+1). -/
theorem hockey_stick (m j : Nat) :
    sumRange 0 (m + 1) (fun k => binom k j) = binom (m + 1) (j + 1) := by
  have aux : ∀ lo len, sumRange lo len (fun k => binom k j) + binom lo (j + 1) =
      binom (lo + len) (j + 1) := by
    intro lo len
    induction len generalizing lo with
    | zero => simp [sumRange]
    | succ len' ih =>
      simp only [sumRange]
      have h1 := ih (lo + 1)
      have h2 : binom lo j + binom lo (j + 1) = binom (lo + 1) (j + 1) := rfl
      have hidx : lo + 1 + len' = lo + (len' + 1) := by omega
      rw [hidx] at h1
      omega
  have h := aux 0 (m + 1)
  have h0 : binom 0 (j + 1) = 0 := rfl
  simp only [Nat.zero_add, h0, Nat.add_zero] at h
  exact h

/-- Helper: sum_{k=1}^{n-1} C(k, j) ≤ C(n, j+1) for all n ≥ 1, j ≥ 0. -/
theorem sum_binom_one_to_pred_le (n j : Nat) (hn : 1 ≤ n) :
    sumRange 1 (n - 1) (fun k => binom k j) ≤ binom n (j + 1) := by
  have hs := hockey_stick (n - 1) j
  have hn_eq : n - 1 + 1 = n := by omega
  rw [hn_eq] at hs
  cases n with
  | zero => omega
  | succ n' =>
    simp only [Nat.add_sub_cancel] at hs ⊢
    simp only [sumRange, Nat.zero_add] at hs
    omega

/-- Iterated hyperplane-section collapse bound:
    Given monotone colengths M_k ≤ M_{n-1} with M_{n-1} ≥ 1, for every 1 ≤ i ≤ n:
      (if i = 1 then 1 else 0) + sum_{k=1}^{n-1} C(k, i-1) * M_k ≤ C(n, i) * M_{n-1}. -/
theorem iterated_hyperplane_bound (n i : Nat) (M : Nat → Nat)
    (hn : 2 ≤ n) (hi : 1 ≤ i) (hin : i ≤ n)
    (hmono : ∀ k, 1 ≤ k → k ≤ n - 1 → M k ≤ M (n - 1))
    (hpos : 1 ≤ M (n - 1)) :
    (if i = 1 then 1 else 0) + sumRange 1 (n - 1) (fun k => binom k (i - 1) * M k)
      ≤ binom n i * M (n - 1) := by
  have hsum_le :
      sumRange 1 (n - 1) (fun k => binom k (i - 1) * M k)
        ≤ sumRange 1 (n - 1) (fun k => binom k (i - 1)) * M (n - 1) := by
    rw [← sumRange_mul_const]
    exact sumRange_add_le 1 (n - 1) _ _ (fun k hk1 hk2 =>
      Nat.mul_le_mul_left _ (hmono k hk1 (by omega)))
  have hhs : sumRange 0 n (fun k => binom k (i - 1)) = binom n i := by
    have h := hockey_stick (n - 1) (i - 1)
    have h1 : n - 1 + 1 = n := by omega
    have h2 : i - 1 + 1 = i := by omega
    rw [h1, h2] at h
    exact h
  have hsplit : sumRange 0 n (fun k => binom k (i - 1)) =
      binom 0 (i - 1) + sumRange 1 (n - 1) (fun k => binom k (i - 1)) := by
    cases n with
    | zero => omega
    | succ n' => rfl
  rw [hsplit] at hhs
  by_cases hi1 : i = 1
  · subst hi1
    have hb0 : ∀ k, binom k 0 = 1 := binom_zero_right
    simp only [↓reduceIte, Nat.sub_self, hb0] at hhs hsum_le ⊢
    have h1 : 1 + (sumRange 1 (n - 1) fun _ => 1) * M (n - 1)
        ≤ (1 + sumRange 1 (n - 1) fun _ => 1) * M (n - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right hpos _
    rw [hhs] at h1
    exact Nat.le_trans (Nat.add_le_add_left hsum_le 1) h1
  · simp only [hi1, ↓reduceIte, Nat.zero_add]
    have hle : sumRange 1 (n - 1) (fun k => binom k (i - 1)) ≤ binom n i := by omega
    exact Nat.le_trans hsum_le (Nat.mul_le_mul_right _ hle)

/-- Sum of integers in a list. -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-- Sum of squares of integers in a list. -/
def sumSqInt : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqInt xs

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have : Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat) := rfl
    rw [this]
    exact Int.natCast_nonneg _

theorem sumSqInt_nonneg : ∀ l : List Int, 0 ≤ sumSqInt l
  | [] => Int.le_refl 0
  | x :: xs => by
    simp only [sumSqInt]
    have hx : 0 ≤ x * x := sq_nonneg_int x
    have hxs := sumSqInt_nonneg xs
    omega

/-- Discrete Cauchy-Schwarz inequality over Int: (sum l)^2 ≤ l.length * sum (x^2). -/
theorem discrete_cauchy_schwarz : ∀ l : List Int,
    sumInt l * sumInt l ≤ (l.length : Int) * sumSqInt l
  | [] => by decide
  | x :: xs => by
    have ih := discrete_cauchy_schwarz xs
    have hkey : ∀ (y : Int) (ys : List Int),
        2 * y * sumInt ys ≤ (ys.length : Int) * (y * y) + sumSqInt ys := by
      intro y ys
      induction ys with
      | nil => simp [sumInt, sumSqInt]
      | cons z zs ihz =>
        simp only [sumInt, sumSqInt, List.length_cons]
        have hsq : 0 ≤ (y - z) * (y - z) := sq_nonneg_int (y - z)
        have hexp : (y - z) * (y - z) = y * y - 2 * y * z + z * z := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm z y, Int.mul_assoc]
          omega
        have hdist : 2 * y * (z + sumInt zs) = 2 * y * z + 2 * y * sumInt zs :=
          Int.mul_add _ _ _
        have hlen : ((zs.length + 1 : Nat) : Int) = (zs.length : Int) + 1 := by omega
        rw [hlen, Int.add_mul, Int.one_mul, hdist]
        omega
    have hk := hkey x xs
    simp only [sumInt, sumSqInt, List.length_cons]
    have hlen : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hlen]
    have hlhs : (x + sumInt xs) * (x + sumInt xs) =
        x * x + 2 * x * sumInt xs + sumInt xs * sumInt xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (sumInt xs) x, Int.mul_assoc]
      omega
    have hrhs : ((xs.length : Int) + 1) * (x * x + sumSqInt xs) =
        x * x + (xs.length : Int) * (x * x) + sumSqInt xs + (xs.length : Int) * sumSqInt xs := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    rw [hlhs, hrhs]
    omega

end HerzogStamate
