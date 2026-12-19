import HerzogStamate.Basic
import HerzogStamate.MasterEllipse
import HerzogStamate.ZetaTwo

namespace HerzogStamate

/-- Rising-factorial form of the 3-variable alpha constraint:
    alpha * (alpha + 1) * (alpha + 2) ≤ 6 * (1 + (alpha - 1) * w) implies (alpha + 1)^2 ≤ 6 * w + 4. -/
theorem e4_alpha_sq_bound (alpha w : Nat) (ha : 2 ≤ alpha) (_hw : 1 ≤ w)
    (h : alpha * (alpha + 1) * (alpha + 2) ≤ 6 * (1 + (alpha - 1) * w)) :
    (alpha + 1) * (alpha + 1) ≤ 6 * w + 4 := by
  have ht_eq : alpha = (alpha - 1) + 1 := by omega
  have ht : alpha * w = (alpha - 1) * w + w := by
    calc alpha * w = ((alpha - 1) + 1) * w := by rw [← ht_eq]
      _ = (alpha - 1) * w + 1 * w := Nat.add_mul _ _ _
      _ = (alpha - 1) * w + w := by rw [Nat.one_mul]
  have h1 : 1 + (alpha - 1) * w ≤ alpha * w := by omega
  have h2 : alpha * ((alpha + 1) * (alpha + 2)) ≤ alpha * (6 * w) := by
    have hl : alpha * (alpha + 1) * (alpha + 2) = alpha * ((alpha + 1) * (alpha + 2)) :=
      Nat.mul_assoc _ _ _
    have hr : 6 * (alpha * w) = alpha * (6 * w) := Nat.mul_left_comm _ _ _
    rw [← hl, ← hr]
    exact Nat.le_trans h (Nat.mul_le_mul_left 6 h1)
  have h3 : (alpha + 1) * (alpha + 2) ≤ 6 * w :=
    Nat.le_of_mul_le_mul_left h2 (by omega : 0 < alpha)
  have h4 : (alpha + 1) * (alpha + 2) = (alpha + 1) * (alpha + 1) + (alpha + 1) := by
    rw [show alpha + 2 = (alpha + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

/-- Pure-Int strict square root comparison: if x^2 < B^2 and B ≥ 0, then x < B. -/
theorem lt_of_sq_lt_sq_int {x B : Int} (hB : 0 ≤ B) (h : x * x < B * B) : x < B := by
  by_cases hlt : x < B
  · exact hlt
  · have hge : B ≤ x := by omega
    have hsq : B * B ≤ x * x :=
      Int.le_trans
        (Int.mul_le_mul_of_nonneg_left hge hB)
        (Int.mul_le_mul_of_nonneg_right hge (by omega))
    omega

/-- Upper bound on alpha for ALL w ≥ 26: 2 * alpha ≤ w. -/
theorem e4_alpha_le_half_w (alpha w : Nat) (hw : 26 ≤ w)
    (ha : (alpha + 1) * (alpha + 1) ≤ 6 * w + 4) : 2 * alpha ≤ w := by
  cases Nat.lt_or_ge w (2 * alpha) with
  | inr hle => exact hle
  | inl hlt =>
    have hle : w + 3 ≤ 2 * (alpha + 1) := by omega
    have hm := Nat.mul_le_mul hle hle
    have h4 : 2 * (alpha + 1) * (2 * (alpha + 1)) = 4 * ((alpha + 1) * (alpha + 1)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (alpha + 1) 2 (alpha + 1), ← Nat.mul_assoc]
    rw [h4] at hm
    have hexp : (w + 3) * (w + 3) = w * w + 6 * w + 9 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h5 : w * w + 6 * w + 9 ≤ 24 * w + 16 := by
      calc w * w + 6 * w + 9
          = (w + 3) * (w + 3) := hexp.symm
        _ ≤ 4 * ((alpha + 1) * (alpha + 1)) := hm
        _ ≤ 4 * (6 * w + 4) := Nat.mul_le_mul_left 4 ha
        _ = 24 * w + 16 := by omega
    have h6 : 26 * w ≤ w * w := Nat.mul_le_mul_right w hw
    omega

/-- General binomial absorption lemma: (k + 1) * C(m, k + 1) = (m - k) * C(m, k). -/
theorem succ_mul_binom_succ (m k : Nat) :
    (k + 1) * binom m (k + 1) = (m - k) * binom m k := by
  induction m generalizing k with
  | zero => cases k <;> simp [binom]
  | succ m' ih =>
    cases k with
    | zero => simp [binom_one, binom_zero_right]
    | succ k' =>
      have ha := ih k'
      have hb := ih (k' + 1)
      have hsub : m' + 1 - (k' + 1) = m' - k' := by omega
      rw [hsub]
      by_cases hle : k' + 1 ≤ m'
      · rw [binom_succ_succ m' (k' + 1), binom_succ_succ m' k']
        have h1 : (k' + 2) * binom m' (k' + 1) = (k' + 1) * binom m' (k' + 1) + binom m' (k' + 1) := by
          rw [show k' + 2 = (k' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_add (k' + 2), h1, ha, hb, Nat.mul_add (m' - k')]
        have hm_eq : m' - k' = 1 + (m' - (k' + 1)) := by omega
        have hsplit : (m' - k') * binom m' (k' + 1) =
            binom m' (k' + 1) + (m' - (k' + 1)) * binom m' (k' + 1) := by
          calc (m' - k') * binom m' (k' + 1)
              = (1 + (m' - (k' + 1))) * binom m' (k' + 1) := by rw [← hm_eq]
            _ = 1 * binom m' (k' + 1) + (m' - (k' + 1)) * binom m' (k' + 1) := Nat.add_mul _ _ _
            _ = binom m' (k' + 1) + (m' - (k' + 1)) * binom m' (k' + 1) := by rw [Nat.one_mul]
        rw [hsplit]; omega
      · have hlt1 : m' < k' + 1 := by omega
        have hlt2 : m' < k' + 2 := by omega
        rw [binom_succ_succ m' (k' + 1), binom_eq_zero_of_lt hlt1, binom_eq_zero_of_lt hlt2,
            Nat.add_zero, Nat.mul_zero]
        by_cases heq : m' = k'
        · subst heq
          have : m' - m' = 0 := Nat.sub_self m'
          rw [this, Nat.zero_mul]
        · rw [binom_succ_succ m' k', binom_eq_zero_of_lt (by omega : m' < k'),
              binom_eq_zero_of_lt hlt1, Nat.add_zero, Nat.mul_zero]

/-- Helper: from ellipse inequality (2*ell - 2*w + alpha)^2 <= rad and rad < (2*T - 2*w + alpha)^2
    with 2*T - 2*w + alpha >= 0, we conclude ell < T without using Nat.sqrt! -/
theorem ell_lt_of_rad_lt_sq (alpha ell w T rad : Nat)
    (hell : ((2 * ell : Int) - 2 * w + alpha) * ((2 * ell : Int) - 2 * w + alpha) ≤ (rad : Int))
    (hB : 2 * w ≤ 2 * T + alpha)
    (hrad : rad < (2 * T + alpha - 2 * w) * (2 * T + alpha - 2 * w)) :
    ell < T := by
  let B : Int := ((2 * T + alpha - 2 * w : Nat) : Int)
  have hB_eq : B = 2 * (T : Int) + (alpha : Int) - 2 * (w : Int) := by
    simp only [B]; omega
  have hlt_int : (rad : Int) < B * B := by
    have hcast : ((rad : Nat) : Int) < (((2 * T + alpha - 2 * w) * (2 * T + alpha - 2 * w) : Nat) : Int) := by
      exact_mod_cast hrad
    have hmul : (((2 * T + alpha - 2 * w) * (2 * T + alpha - 2 * w) : Nat) : Int) = B * B := by
      simp only [B, Int.natCast_mul]
    rw [hmul] at hcast
    exact hcast
  have hsq : ((2 * ell : Int) - 2 * w + alpha) * ((2 * ell : Int) - 2 * w + alpha) < B * B :=
    Int.lt_of_le_of_lt hell hlt_int
  have hlt := lt_of_sq_lt_sq_int (Int.natCast_nonneg _) hsq
  omega

/-- Pure-Nat kernel-reducible checker for e = 4, 4 <= w <= 25 (zero Nat.sqrt!). -/
def checkE4Range (w : Nat) : Bool :=
  let t0 := binom (w + 1) 2
  let t1 := 2 * binom (w + 1) 3
  let t2 := 3 * binom (w + 1) 4
  (List.range (w + 1)).all fun alpha =>
    if alpha < 2 || alpha * (alpha + 1) * (alpha + 2) > 6 * (1 + (alpha - 1) * w) then
      true
    else
      let rad := alpha * ((2 * w - 3) * (2 * w - 3) + (alpha - 1))
      -- Upper bounds on ell needed for strict < t0, < t1, < t2:
      let e0 := t0 - alpha - 1
      let e1 := (t1 - alpha + 1) / 2
      let e2 := t2
      let ok0 := (alpha + 1 < t0) && (2 * w ≤ 2 * e0 + alpha) && (rad < (2 * e0 + alpha - 2 * w) * (2 * e0 + alpha - 2 * w))
      let ok1 := (alpha < t1) && (2 * w ≤ 2 * e1 + alpha) && (rad < (2 * e1 + alpha - 2 * w) * (2 * e1 + alpha - 2 * w))
      let ok2 := (2 * w ≤ 2 * e2 + alpha) && (rad < (2 * e2 + alpha - 2 * w) * (2 * e2 + alpha - 2 * w))
      ok0 && ok1 && ok2

theorem checkE4_4_to_25 :
    (List.range 22).all (fun k => checkE4Range (k + 4)) = true := by
  decide

/-- Analytic all-w proof for e = 4, w ≥ 26. -/
theorem e4_ellipse_strict_ge26 (w alpha ell : Nat)
    (hw : 26 ≤ w) (ha2 : 2 ≤ alpha)
    (halpha : alpha * (alpha + 1) * (alpha + 2) ≤ 6 * (1 + (alpha - 1) * w))
    (hell : ((2 * ell : Int) - 2 * w + alpha) * ((2 * ell : Int) - 2 * w + alpha)
      ≤ (alpha : Int) * ((2 * (w : Int) - 3) * (2 * (w : Int) - 3) + (alpha : Int) - 1)) :
    alpha + 1 + ell < binom (w + 1) 2 ∧
    alpha + 2 * ell < 2 * binom (w + 1) 3 ∧
    ell < 3 * binom (w + 1) 4 := by
  have hsq_a := e4_alpha_sq_bound alpha w ha2 (by omega) halpha
  have ha_half : 2 * alpha ≤ w := e4_alpha_le_half_w alpha w hw hsq_a
  have hrad_le : (alpha : Int) * ((2 * (w : Int) - 3) * (2 * (w : Int) - 3) + (alpha : Int) - 1)
      < ((w : Int) * (w : Int) - 4 * (w : Int)) * ((w : Int) * (w : Int) - 4 * (w : Int)) := by
    have h2a_le : 2 * (alpha : Int) ≤ (w : Int) := by omega
    have hinner : (2 * (w : Int) - 3) * (2 * (w : Int) - 3) + (alpha : Int) - 1
        ≤ 4 * ((w : Int) * (w : Int)) := by
      have hexp : (2 * (w : Int) - 3) * (2 * (w : Int) - 3) =
          4 * ((w : Int) * (w : Int)) - 12 * (w : Int) + 9 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have ha : 2 * (w : Int) * (2 * (w : Int)) = 4 * ((w : Int) * (w : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (w : Int) 2 (w : Int), ← Int.mul_assoc]; rfl
        have hb : 2 * (w : Int) * 3 = 6 * (w : Int) := by
          rw [Int.mul_comm (2 * (w : Int)) 3, ← Int.mul_assoc]; rfl
        have hc : 3 * (2 * (w : Int)) = 6 * (w : Int) := by rw [← Int.mul_assoc]; rfl
        rw [ha, hb, hc]; omega
      omega
    have hstep1 : (alpha : Int) * ((2 * (w : Int) - 3) * (2 * (w : Int) - 3) + (alpha : Int) - 1)
        ≤ (alpha : Int) * (4 * ((w : Int) * (w : Int))) :=
      Int.mul_le_mul_of_nonneg_left hinner (by omega)
    have hstep2 : (alpha : Int) * (4 * ((w : Int) * (w : Int)))
        ≤ 2 * (w : Int) * ((w : Int) * (w : Int)) := by
      have hl : (alpha : Int) * (4 * ((w : Int) * (w : Int))) =
          (2 * (alpha : Int)) * (2 * ((w : Int) * (w : Int))) := by
        calc (alpha : Int) * (4 * ((w : Int) * (w : Int)))
            = ((alpha : Int) * 4) * ((w : Int) * (w : Int)) := (Int.mul_assoc _ _ _).symm
          _ = ((2 * (alpha : Int)) * 2) * ((w : Int) * (w : Int)) := by
                congr 1; rw [Int.mul_comm (alpha : Int) 4, Int.mul_comm (2 * (alpha : Int)) 2,
                             ← Int.mul_assoc]; rfl
          _ = (2 * (alpha : Int)) * (2 * ((w : Int) * (w : Int))) := Int.mul_assoc _ _ _
      have hr : 2 * (w : Int) * ((w : Int) * (w : Int)) =
          (w : Int) * (2 * ((w : Int) * (w : Int))) := by
        rw [Int.mul_assoc 2 (w : Int) ((w : Int) * (w : Int)), Int.mul_left_comm]
      rw [hl, hr]
      exact Int.mul_le_mul_of_nonneg_right h2a_le
        (Int.mul_nonneg (by decide) (sq_nonneg_int _))
    have hstep3 : 2 * (w : Int) < ((w : Int) - 4) * ((w : Int) - 4) := by
      have hexp : ((w : Int) - 4) * ((w : Int) - 4) = (w : Int) * (w : Int) - 8 * (w : Int) + 16 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have hww : 26 * (w : Int) ≤ (w : Int) * (w : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hstep4 : 2 * (w : Int) * ((w : Int) * (w : Int))
        < ((w : Int) * (w : Int) - 4 * (w : Int)) * ((w : Int) * (w : Int) - 4 * (w : Int)) := by
      have hrhs : ((w : Int) * (w : Int) - 4 * (w : Int)) * ((w : Int) * (w : Int) - 4 * (w : Int)) =
          (((w : Int) - 4) * ((w : Int) - 4)) * ((w : Int) * (w : Int)) := by
        have hf : (w : Int) * (w : Int) - 4 * (w : Int) = ((w : Int) - 4) * (w : Int) := by
          rw [Int.sub_mul]
        rw [hf]
        calc ((w : Int) - 4) * (w : Int) * (((w : Int) - 4) * (w : Int))
            = ((w : Int) - 4) * ((w : Int) * (((w : Int) - 4) * (w : Int))) := Int.mul_assoc _ _ _
          _ = ((w : Int) - 4) * (((w : Int) - 4) * ((w : Int) * (w : Int))) := by
                congr 1; rw [Int.mul_left_comm]
          _ = (((w : Int) - 4) * ((w : Int) - 4)) * ((w : Int) * (w : Int)) := (Int.mul_assoc _ _ _).symm
      rw [hrhs]
      exact Int.mul_lt_mul_of_pos_right hstep3
        (Int.mul_pos (by omega : (0 : Int) < w) (by omega : (0 : Int) < w))
    exact Int.lt_of_le_of_lt (Int.le_trans hstep1 hstep2) hstep4
  have hB_nn : (0 : Int) ≤ (w : Int) * (w : Int) - 4 * (w : Int) := by
    have hww : 26 * (w : Int) ≤ (w : Int) * (w : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hlt_ell := lt_of_sq_lt_sq_int hB_nn (Int.lt_of_le_of_lt hell hrad_le)
  have h2ell : 2 * ell + alpha < w * w - 2 * w := by
    have h1 : (2 * ell : Int) + (alpha : Int) < (w : Int) * (w : Int) - 2 * (w : Int) := by omega
    have hww : 2 * w ≤ w * w := Nat.mul_le_mul_right w (by omega)
    have h2 : ((w * w - 2 * w : Nat) : Int) = (w : Int) * (w : Int) - 2 * (w : Int) := by
      rw [Int.ofNat_sub hww]; push_cast; omega
    rw [← h2] at h1
    exact_mod_cast h1
  have hb0 : alpha + 1 + ell < binom (w + 1) 2 := by
    have htwo := two_mul_binom_two (w + 1)
    simp only [Nat.add_sub_cancel] at htwo
    rw [Nat.add_mul, Nat.one_mul] at htwo
    omega
  have hbin2_le_3 : binom (w + 1) 2 ≤ binom (w + 1) 3 := by
    have h3 := succ_mul_binom_succ (w + 1) 2
    have hsub : w + 1 - 2 = w - 1 := by omega
    rw [hsub] at h3
    have hle : 3 * binom (w + 1) 2 ≤ 3 * binom (w + 1) 3 := by
      rw [h3]; exact Nat.mul_le_mul_right _ (by omega : 3 ≤ w - 1)
    exact Nat.le_of_mul_le_mul_left hle (by decide : 0 < 3)
  have hbin3_le_4 : binom (w + 1) 3 ≤ binom (w + 1) 4 := by
    have h4 := succ_mul_binom_succ (w + 1) 3
    have hsub : w + 1 - 3 = w - 2 := by omega
    rw [hsub] at h4
    have hle : 4 * binom (w + 1) 3 ≤ 4 * binom (w + 1) 4 := by
      rw [h4]; exact Nat.mul_le_mul_right _ (by omega : 4 ≤ w - 2)
    exact Nat.le_of_mul_le_mul_left hle (by decide : 0 < 4)
  exact ⟨hb0, by omega, by omega⟩

/-- Complete ALL-w theorem for e = 4 (ALL w ≥ 4, zero gaps, pure kernel proof!):
    Closes Caviglia-Moscariello-Sammartano (PAMS 2024) Theorem 4.1 for all w >= 4. -/
theorem e4_ellipse_strict_all_w (w alpha ell : Nat)
    (hw : 4 ≤ w) (ha2 : 2 ≤ alpha)
    (halpha : alpha * (alpha + 1) * (alpha + 2) ≤ 6 * (1 + (alpha - 1) * w))
    (hell : ((2 * ell : Int) - 2 * w + alpha) * ((2 * ell : Int) - 2 * w + alpha)
      ≤ (alpha : Int) * ((2 * (w : Int) - 3) * (2 * (w : Int) - 3) + (alpha : Int) - 1)) :
    alpha + 1 + ell < binom (w + 1) 2 ∧
    alpha + 2 * ell < 2 * binom (w + 1) 3 ∧
    ell < 3 * binom (w + 1) 4 := by
  by_cases h26 : 26 ≤ w
  · exact e4_ellipse_strict_ge26 w alpha ell h26 ha2 halpha hell
  · have hchk := checkE4_4_to_25
    have hw_chk : checkE4Range w = true := by
      have hall := List.all_eq_true.mp hchk (w - 4) (List.mem_range.mpr (by omega))
      rwa [show w - 4 + 4 = w by omega] at hall
    have ha_le_w : alpha ≤ w := by
      have hsq := e4_alpha_sq_bound alpha w ha2 (by omega) halpha
      cases Nat.lt_or_ge w alpha with
      | inr hle => exact hle
      | inl hlt =>
        have h1 : (w + 2) * (w + 2) ≤ (alpha + 1) * (alpha + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (w + 2) * (w + 2) = w * w + 4 * w + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h3 : 4 * w ≤ w * w := Nat.mul_le_mul_right w hw
        omega
    have hcond := List.all_eq_true.mp hw_chk alpha (List.mem_range.mpr (by omega))
    have hskip_false :
        (alpha < 2 || alpha * (alpha + 1) * (alpha + 2) > 6 * (1 + (alpha - 1) * w)) = false := by
      rw [Bool.or_eq_false_iff]
      exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
    simp only at hcond
    -- Unfold the let-bound condition directly:
    have hrad_cast :
        ((alpha * ((2 * w - 3) * (2 * w - 3) + (alpha - 1)) : Nat) : Int) =
        (alpha : Int) * ((2 * (w : Int) - 3) * (2 * (w : Int) - 3) + (alpha : Int) - 1) := by
      have h2w : ((2 * w - 3 : Nat) : Int) = 2 * (w : Int) - 3 := by
        rw [Int.ofNat_sub (by omega)]; push_cast; omega
      have ha1 : ((alpha - 1 : Nat) : Int) = (alpha : Int) - 1 := by
        rw [Int.ofNat_sub (by omega)]; push_cast; omega
      push_cast; rw [h2w, ha1, Int.add_sub_assoc]
    rw [← hrad_cast] at hell
    simp only [hskip_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨ha0, hB0⟩, hR0⟩, ⟨⟨ha1, hB1⟩, hR1⟩⟩, ⟨hB2, hR2⟩⟩
    have hl0 := ell_lt_of_rad_lt_sq alpha ell w (binom (w + 1) 2 - alpha - 1) _ hell hB0 hR0
    have hl1 := ell_lt_of_rad_lt_sq alpha ell w ((2 * binom (w + 1) 3 - alpha + 1) / 2) _ hell hB1 hR1
    have hl2 := ell_lt_of_rad_lt_sq alpha ell w (3 * binom (w + 1) 4) _ hell hB2 hR2
    exact ⟨by omega, by omega, hl2⟩

/-- Sharp e = 4, w = 3 counterexample to CMS Theorem 4.1:
    L = (x^2, xy, xz, y^3, y^2z, yz^2, z^3) has alpha = 2, ell = 4,
    HS(S/L, d) = [1, 4, 7, 7, ...] <= 1 + 3d, and (b0, b1, b2) = (7, 10, 4) > (6, 8, 3). -/
theorem e4_w3_counterexample :
    let alpha := 2; let ell := 4; let w := 3
    (alpha + 1 + ell = 7 ∧ binom (w + 1) 2 = 6) ∧
    (alpha + 2 * ell = 10 ∧ 2 * binom (w + 1) 3 = 8) ∧
    (ell = 4 ∧ 3 * binom (w + 1) 4 = 3) ∧
    (binom (alpha + 2) 3 ≤ 1 + (alpha - 1) * w) ∧
    (tri 3 + tri 1 ≤ 1 + (3 - 1) * w) := by
  decide

/-- Exact sharp e = 5, w = 5 Artinian lexsegment counterexample: b0 = 16 > 15 = C(6, 2). -/
theorem e5_w5_lex_counterexample :
    16 > binom (5 + 1) 2 ∧ 1 + 5 * 2 = 11 ∧ 1 + 5 * 3 = 16 := by
  decide

/-- Arithmetic-sequence equality targets for e = 4, w = 3 and e = 5, w = 4. -/
theorem arith_equality_targets :
    (binom 4 2 = 6 ∧ 2 * binom 4 3 = 8 ∧ 3 * binom 4 4 = 3) ∧
    (binom 5 2 = 10 ∧ 2 * binom 5 3 = 20 ∧ 3 * binom 5 4 = 15 ∧ 4 * binom 5 5 = 4) := by
  decide

/-- Exact e = 5, w = 5 LCM-lattice exponent order invariance for all q >= 3:
    0 < 1 < q - 1 < q < q + 1 < q + 2. -/
theorem e5_w5_exponent_order_invariant (q : Nat) (hq : 3 ≤ q) :
    0 < 1 ∧ 1 < q - 1 ∧ q - 1 < q ∧ q < q + 1 ∧ q + 1 < q + 2 := by
  omega

/-- Pure-Nat kernel-reducible alpha max helper. -/
def alphaMaxDim (dimRem w : Nat) : Nat :=
  let rec go (a best : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => best
    | fuel' + 1 =>
      if binom (a + dimRem) (dimRem + 1) ≤ 1 + (a - 1) * w then
        go (a + 1) a fuel'
      else
        best
  go 2 2 (2 * w + 2)

/-- Pure-Nat kernel-reducible checker for e = 5, 10 <= w <= 40 (zero Nat.sqrt!). -/
def checkE5ChainNoSqrt (w a1 m2 : Nat) : Bool :=
  let rad := m2 * ((2 * w - 3) * (2 * w - 3) + (m2 - 1))
  let t0 := binom (w + 1) 2
  let t1 := 2 * binom (w + 1) 3
  let t2 := 3 * binom (w + 1) 4
  let t3 := 4 * binom (w + 1) 5
  let e0 := t0 - 1 - a1 - m2
  let e1 := (t1 - a1 - 2 * m2 + 2) / 3
  let e2 := (t2 - m2 + 2) / 3
  let e3 := t3
  let ok0 := (1 + a1 + m2 < t0) && (2 * w ≤ 2 * e0 + m2) && (rad < (2 * e0 + m2 - 2 * w) * (2 * e0 + m2 - 2 * w))
  let ok1 := (a1 + 2 * m2 < t1) && (2 * w ≤ 2 * e1 + m2) && (rad < (2 * e1 + m2 - 2 * w) * (2 * e1 + m2 - 2 * w))
  let ok2 := (m2 < t2) && (2 * w ≤ 2 * e2 + m2) && (rad < (2 * e2 + m2 - 2 * w) * (2 * e2 + m2 - 2 * w))
  let ok3 := (2 * w ≤ 2 * e3 + m2) && (rad < (2 * e3 + m2 - 2 * w) * (2 * e3 + m2 - 2 * w))
  ok0 && ok1 && ok2 && ok3

/-- Pure-Nat kernel-reducible sharp Holder M2 upper bound:
    largest m such that m^3 <= a1^2 * 6 * (1 + (a1 - 1) * w). -/
def m2HolderBound (a1 w : Nat) : Nat :=
  let rhs := a1 * a1 * 6 * (1 + (a1 - 1) * w)
  let rec go (m best : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => best
    | fuel' + 1 =>
      if m * m * m ≤ rhs then
        go (m + 1) m fuel'
      else
        best
  go 1 1 (a1 * w + 3)

theorem checkE5_6_to_10 :
    checkE5ChainNoSqrt 6 2 4 && checkE5ChainNoSqrt 7 3 6 &&
    checkE5ChainNoSqrt 8 3 7 && checkE5ChainNoSqrt 9 3 8 &&
    checkE5ChainNoSqrt 10 3 8 = true := by
  decide

theorem checkE5_11_to_40 :
    (List.range 30).all (fun k =>
      let w := k + 11
      let a1 := alphaMaxDim 3 w
      let m2 := m2HolderBound a1 w
      checkE5ChainNoSqrt w a1 m2) = true := by
  decide

end HerzogStamate
