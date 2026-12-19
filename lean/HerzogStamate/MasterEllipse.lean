import HerzogStamate.Basic

namespace HerzogStamate

/-- Sum of `2 * tri(t)` = `t * (t + 1)` over a list of naturals. -/
def sumTwoTri : List Nat → Int
  | [] => 0
  | t :: ts => (t : Int) * ((t : Int) + 1) + sumTwoTri ts

/-- Sum of naturals as an Int. -/
def sumNatAsInt : List Nat → Int
  | [] => 0
  | t :: ts => (t : Int) + sumNatAsInt ts

/-- Sum of squares of naturals as an Int. -/
def sumSqNatAsInt : List Nat → Int
  | [] => 0
  | t :: ts => (t : Int) * (t : Int) + sumSqNatAsInt ts

theorem sumTwoTri_eq (l : List Nat) :
    sumTwoTri l = sumSqNatAsInt l + sumNatAsInt l := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [sumTwoTri, sumSqNatAsInt, sumNatAsInt, ih]
    rw [Int.mul_add, Int.mul_one]
    omega

theorem cast_sumInt_eq (l : List Nat) :
    sumInt (l.map (fun t : Nat => (t : Int))) = sumNatAsInt l := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [sumInt, sumNatAsInt, ih]

theorem cast_sumSqInt_eq (l : List Nat) :
    sumSqInt (l.map (fun t : Nat => (t : Int))) = sumSqNatAsInt l := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [sumSqInt, sumSqNatAsInt, ih]

/-- List Cauchy-Schwarz for naturals: (sum l)^2 ≤ l.length * sum (t^2). -/
theorem nat_list_cauchy_schwarz (l : List Nat) :
    sumNatAsInt l * sumNatAsInt l ≤ (l.length : Int) * sumSqNatAsInt l := by
  have h := discrete_cauchy_schwarz (l.map (fun t : Nat => (t : Int)))
  rw [cast_sumInt_eq, cast_sumSqInt_eq, List.length_map] at h
  exact h

/-- Master Ellipse Theorem (algebraic core over Int):
    Given t1, s1, m, w : Int with m ≥ 1 (here m = M - 1 = |O_{k-1}| - 1) and the
    simplicial-Cauchy-Schwarz inequality:
      m * (t1*(t1+1) - 2*t1*w - 2*(1 - w)) + (s1*s1 + m*s1) ≤ 0,
    we conclude:
      (2*(t1 + s1) - 2*w + (m + 1))^2 ≤ (m + 1) * ((2*w - 3)^2 + m). -/
theorem master_ellipse_int (t1 s1 m w : Int) (hm : 1 ≤ m)
    (hcs : m * (t1 * t1 + t1) + s1 * s1 + m * s1 ≤ 2 * m * (1 + (t1 - 1) * w)) :
    (2 * (t1 + s1) - 2 * w + (m + 1)) * (2 * (t1 + s1) - 2 * w + (m + 1))
      ≤ (m + 1) * ((2 * w - 3) * (2 * w - 3) + m) := by
  -- Define u = 2*t1 - 2*w + 1 and v = 2*s1 + m.
  -- Notice: u + v = 2*(t1 + s1) - 2*w + (m + 1)!
  let u : Int := 2 * t1 - 2 * w + 1
  let v : Int := 2 * s1 + m
  have hsum : 2 * (t1 + s1) - 2 * w + (m + 1) = u + v := by
    simp only [u, v]; omega
  -- Key nonnegativity: 0 ≤ (m*u - v)^2
  have hsq : 0 ≤ (m * u - v) * (m * u - v) := sq_nonneg_int _
  -- Expand (m+1)*(m*u^2 + v^2) - m*(u+v)^2 = (m*u - v)^2 ≥ 0!
  have hcs2 : m * ((u + v) * (u + v)) ≤ (m + 1) * (m * (u * u) + v * v) := by
    have hdiff :
        (m + 1) * (m * (u * u) + v * v) - m * ((u + v) * (u + v))
          = (m * u - v) * (m * u - v) := by
      have h1 : (u + v) * (u + v) = u * u + 2 * u * v + v * v := by
        calc (u + v) * (u + v) = u * (u + v) + v * (u + v) := Int.add_mul u v (u + v)
          _ = (u * u + u * v) + (v * u + v * v) := by
              rw [Int.mul_add u u v, Int.mul_add v u v]
          _ = (u * u + u * v) + (u * v + v * v) := by rw [Int.mul_comm v u]
          _ = u * u + (u * v + u * v) + v * v := by omega
          _ = u * u + 2 * u * v + v * v := by
              have : 2 * u * v = u * v + u * v := by
                rw [Int.mul_assoc 2 u v, Int.two_mul]
              rw [this]
      have h2 : (m * u - v) * (m * u - v) =
          m * m * (u * u) - 2 * m * u * v + v * v := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have ha : m * u * (m * u) = m * m * (u * u) := by
          simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm]
        have hb : v * (m * u) = m * u * v := by
          rw [Int.mul_comm v (m * u)]
        have hc : 2 * m * u * v = m * u * v + m * u * v := by
          rw [Int.mul_assoc 2 m u, Int.mul_assoc 2 (m * u) v]; omega
        rw [ha, hb, hc]; omega
      have h3 : (m + 1) * (m * (u * u) + v * v) =
          m * m * (u * u) + m * (u * u) + m * (v * v) + v * v := by
        rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_assoc]
        omega
      have h4 : m * (u * u + 2 * u * v + v * v) =
          m * (u * u) + 2 * m * u * v + m * (v * v) := by
        rw [Int.mul_add, Int.mul_add]
        have hc : m * (2 * u * v) = 2 * m * u * v := by
          rw [← Int.mul_assoc m (2 * u) v, ← Int.mul_assoc m 2 u, Int.mul_comm m 2]
        rw [hc]
      rw [h1, h2, h3, h4]; omega
    omega
  -- Now prove the ellipse inequality: m*u^2 + v^2 ≤ m*((2*w - 3)^2 + m)!
  have hell : m * (u * u) + v * v ≤ m * ((2 * w - 3) * (2 * w - 3) + m) := by
    have hu2 : u * u = 4 * (t1 * t1) - 8 * t1 * w + 4 * t1 + 4 * (w * w) - 4 * w + 1 := by
      simp only [u]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.mul_one, Int.one_mul]
      have h1 : 2 * t1 * (2 * t1) = 4 * (t1 * t1) := by
        rw [Int.mul_assoc, Int.mul_left_comm t1 2 t1, ← Int.mul_assoc]; rfl
      have h2 : 2 * t1 * (2 * w) = 4 * (t1 * w) := by
        rw [Int.mul_assoc, Int.mul_left_comm t1 2 w, ← Int.mul_assoc]; rfl
      have h3 : 2 * w * (2 * t1) = 4 * (t1 * w) := by
        rw [Int.mul_comm (2 * w) (2 * t1), h2]
      have h4 : 2 * w * (2 * w) = 4 * (w * w) := by
        rw [Int.mul_assoc, Int.mul_left_comm w 2 w, ← Int.mul_assoc]; rfl
      rw [h1, h2, h3, h4]; simp only [Int.mul_assoc]; omega
    have hv2 : v * v = 4 * (s1 * s1) + 4 * m * s1 + m * m := by
      simp only [v]
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : 2 * s1 * (2 * s1) = 4 * (s1 * s1) := by
        rw [Int.mul_assoc, Int.mul_left_comm s1 2 s1, ← Int.mul_assoc]; rfl
      have h2 : m * (2 * s1) = 2 * m * s1 := by
        rw [← Int.mul_assoc, Int.mul_comm m 2]
      have h3 : 2 * s1 * m = 2 * m * s1 := by
        rw [Int.mul_comm (2 * s1) m, h2]
      have h4 : 4 * m * s1 = 2 * m * s1 + 2 * m * s1 := by
        rw [Int.mul_assoc 4 m s1, Int.mul_assoc 2 m s1]; omega
      rw [h1, h2, h3, h4]; omega
    have hw3 : (2 * w - 3) * (2 * w - 3) = 4 * (w * w) - 12 * w + 9 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h1 : 2 * w * (2 * w) = 4 * (w * w) := by
        rw [Int.mul_assoc, Int.mul_left_comm w 2 w, ← Int.mul_assoc]; rfl
      have h2 : 2 * w * 3 = 6 * w := by rw [Int.mul_comm (2 * w) 3, ← Int.mul_assoc]; rfl
      have h3 : 3 * (2 * w) = 6 * w := by rw [← Int.mul_assoc]; rfl
      rw [h1, h2, h3]; omega
    have hcs4 : 4 * (m * (t1 * t1 + t1) + s1 * s1 + m * s1)
        ≤ 4 * (2 * m * (1 + (t1 - 1) * w)) := Int.mul_le_mul_of_nonneg_left hcs (by decide)
    have hmul_u : m * (u * u) =
        4 * m * (t1 * t1 + t1) - 8 * m * (t1 * w) + m * (4 * (w * w) - 4 * w + 1) := by
      rw [hu2]
      have hA : m * (4 * (t1 * t1)) = 4 * m * (t1 * t1) := by
        rw [← Int.mul_assoc m 4 (t1 * t1), Int.mul_comm m 4]
      have hB : m * (4 * t1) = 4 * m * t1 := by
        rw [← Int.mul_assoc m 4 t1, Int.mul_comm m 4]
      have hC : m * (8 * t1 * w) = 8 * m * (t1 * w) := by
        rw [Int.mul_assoc 8 t1 w, ← Int.mul_assoc m 8 (t1 * w), Int.mul_comm m 8]
      have hD : 4 * m * (t1 * t1 + t1) = 4 * m * (t1 * t1) + 4 * m * t1 := Int.mul_add _ _ _
      have hE : m * (4 * (w * w) - 4 * w + 1) = m * (4 * (w * w)) - m * (4 * w) + m * 1 := by
        rw [Int.mul_add m (4 * (w * w) - 4 * w) 1, Int.mul_sub m (4 * (w * w)) (4 * w)]
      have hF : m * (4 * (t1 * t1) - 8 * t1 * w + 4 * t1) = 4 * m * (t1 * t1 + t1) - 8 * m * (t1 * w) := by
        rw [Int.mul_add m (4 * (t1 * t1) - 8 * t1 * w) (4 * t1),
            Int.mul_sub m (4 * (t1 * t1)) (8 * t1 * w), hA, hB, hC, hD]
        omega
      calc m * (4 * (t1 * t1) - 8 * t1 * w + 4 * t1 + 4 * (w * w) - 4 * w + 1)
          = m * (4 * (t1 * t1) - 8 * t1 * w + 4 * t1 + (4 * (w * w) - 4 * w + 1)) := by
              congr 1; omega
        _ = m * (4 * (t1 * t1) - 8 * t1 * w + 4 * t1) + m * (4 * (w * w) - 4 * w + 1) :=
              Int.mul_add _ _ _
        _ = 4 * m * (t1 * t1 + t1) - 8 * m * (t1 * w) + m * (4 * (w * w) - 4 * w + 1) := by
              rw [hF]
    have hrhs_exp : m * ((2 * w - 3) * (2 * w - 3) + m) =
        m * (4 * (w * w) - 12 * w + 9) + m * m := by
      rw [hw3, Int.mul_add]
    have hlhs_cs : 4 * (m * (t1 * t1 + t1) + s1 * s1 + m * s1) =
        4 * m * (t1 * t1 + t1) + 4 * (s1 * s1) + 4 * m * s1 := by
      rw [Int.mul_add, Int.mul_add, Int.mul_assoc 4 m s1, Int.mul_assoc 4 m (t1*t1+t1)]
    have hrhs_cs : 4 * (2 * m * (1 + (t1 - 1) * w)) =
        8 * m + 8 * m * (t1 * w) - 8 * m * w := by
      have ht : (t1 - 1) * w = t1 * w - w := by rw [Int.sub_mul, Int.one_mul]
      rw [ht, Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_sub]
      have ha : 4 * (2 * m) = 8 * m := by rw [← Int.mul_assoc]; rfl
      have hb : 4 * (2 * m * (t1 * w)) = 8 * m * (t1 * w) := by
        rw [← Int.mul_assoc 4 (2 * m) (t1 * w), ha]
      have hc : 4 * (2 * m * w) = 8 * m * w := by
        rw [← Int.mul_assoc 4 (2 * m) w, ha]
      rw [ha, hb, hc]; omega
    rw [hmul_u, hv2, hrhs_exp]
    rw [hlhs_cs, hrhs_cs] at hcs4
    have hdiff_w : m * (4 * (w * w) - 12 * w + 9) - m * (4 * (w * w) - 4 * w + 1) =
        8 * m - 8 * m * w := by
      rw [← Int.mul_sub]
      have hi : (4 * (w * w) - 12 * w + 9) - (4 * (w * w) - 4 * w + 1) = 8 - 8 * w := by omega
      rw [hi, Int.mul_sub, Int.mul_comm m 8, ← Int.mul_assoc m 8 w, Int.mul_comm m 8]
    omega
  -- Combine hcs2 and hell: m * (u+v)^2 ≤ (m+1) * m * ((2w-3)^2 + m), cancel m ≥ 1!
  have hcomb : m * ((u + v) * (u + v)) ≤ m * ((m + 1) * ((2 * w - 3) * (2 * w - 3) + m)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hell (by omega : (0 : Int) ≤ m + 1)
    have h2 : (m + 1) * (m * ((2 * w - 3) * (2 * w - 3) + m)) =
        m * ((m + 1) * ((2 * w - 3) * (2 * w - 3) + m)) := Int.mul_left_comm _ _ _
    rw [h2] at h1
    exact Int.le_trans hcs2 h1
  rw [hsum]
  exact Int.le_of_mul_le_mul_left hcomb (by omega : (0 : Int) < m)

/-- Master Ellipse Theorem directly from a list `rest` of terms t_u (u ∈ O_{k-1} \ {1}):
    Given rest.length ≥ 1 (so M = rest.length + 1 ≥ 2) and the simplicial inequality
      t1*(t1+1) + sum_{t in rest} t*(t+1) ≤ 2*(1 + (t1 - 1)*w),
    the total colength ell = t1 + sum rest satisfies:
      (2*ell - 2*w + M)^2 ≤ M * ((2*w - 3)^2 + M - 1). -/
theorem master_ellipse_from_list (t1 w : Nat) (rest : List Nat) (hM : 1 ≤ rest.length)
    (hsimp : (t1 : Int) * ((t1 : Int) + 1) + sumTwoTri rest
      ≤ 2 * (1 + ((t1 : Int) - 1) * (w : Int))) :
    let M : Int := (rest.length : Int) + 1
    let ell : Int := (t1 : Int) + sumNatAsInt rest
    (2 * ell - 2 * (w : Int) + M) * (2 * ell - 2 * (w : Int) + M)
      ≤ M * ((2 * (w : Int) - 3) * (2 * (w : Int) - 3) + M - 1) := by
  have hm : (1 : Int) ≤ (rest.length : Int) := by omega
  have hcs_list := nat_list_cauchy_schwarz rest
  rw [sumTwoTri_eq, ← Int.add_assoc] at hsimp
  have hmul : (rest.length : Int) * ((t1 : Int) * ((t1 : Int) + 1) + sumSqNatAsInt rest + sumNatAsInt rest)
      ≤ (rest.length : Int) * (2 * (1 + ((t1 : Int) - 1) * (w : Int))) :=
    Int.mul_le_mul_of_nonneg_left hsimp (by omega)
  have hcs :
      (rest.length : Int) * ((t1 : Int) * (t1 : Int) + (t1 : Int))
        + sumNatAsInt rest * sumNatAsInt rest
        + (rest.length : Int) * sumNatAsInt rest
      ≤ 2 * (rest.length : Int) * (1 + ((t1 : Int) - 1) * (w : Int)) := by
    have h1 : (t1 : Int) * ((t1 : Int) + 1) = (t1 : Int) * (t1 : Int) + (t1 : Int) := by
      rw [Int.mul_add, Int.mul_one]
    have h2 : (rest.length : Int) * (2 * (1 + ((t1 : Int) - 1) * (w : Int))) =
        2 * (rest.length : Int) * (1 + ((t1 : Int) - 1) * (w : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (rest.length : Int) 2]
    rw [h1] at hmul
    rw [h2] at hmul
    rw [Int.mul_add, Int.mul_add] at hmul
    omega
  have hres := master_ellipse_int (t1 : Int) (sumNatAsInt rest) (rest.length : Int) (w : Int) hm hcs
  have heq : (2 * (w : Int) - 3) * (2 * (w : Int) - 3) + ((rest.length : Int) + 1) - 1 =
      (2 * (w : Int) - 3) * (2 * (w : Int) - 3) + (rest.length : Int) := by omega
  change (2 * ((t1 : Int) + sumNatAsInt rest) - 2 * (w : Int) + ((rest.length : Int) + 1)) *
      (2 * ((t1 : Int) + sumNatAsInt rest) - 2 * (w : Int) + ((rest.length : Int) + 1))
    ≤ ((rest.length : Int) + 1) *
      ((2 * (w : Int) - 3) * (2 * (w : Int) - 3) + ((rest.length : Int) + 1) - 1)
  rw [heq]
  exact hres

end HerzogStamate
