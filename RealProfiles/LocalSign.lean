module

public import RealProfiles.Steps

/-! # An eight-cost estimate from a local condition on four consecutive signs -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section


/-- Along a double step compare the two endpoints to the product of
the two prescribed signs. No cost is incurred for the intermediate square. -/
theorem pair_triangle {a b c s t : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    1 - s*t*(a*c) ≤ (1-s*(a*b))+(1-t*(b*c)) := by
  have h := sign_triangle (a:=s*a) (c:=t*c)
    (by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg a) hs).trans ha)
    hb (by rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg c) ht).trans hc)
  linarith

theorem sign_cost {a b s : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hs : |s| ≤ 1) :
    0 ≤ 1-s*(a*b) := by
  have h : |s*(a*b)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) hs).trans
      ((mul_le_of_le_one_left (abs_nonneg b) ha).trans hb)
  exact sub_nonneg.mpr ((le_abs_self _).trans h)

/-- If the middle edge has the opposite orientation, both outside edges
must have the preferred one. This dichotomy gives the constant eight. -/
theorem local_four {a b c d e p q r s u : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) (he : |e| ≤ 1)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1) (hu : |u| ≤ 1)
    (hor : q*r = u ∨ p*q = u ∧ r*s = u) :
    1-u*(a*c+2*(b*d)+c*e)-a*e ≤
      2*((1-p*(a*b))+(1-q*(b*c))+(1-r*(c*d))+(1-s*(d*e))) := by
  have hcu : |u*c| ≤ 1 := by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg c) hu).trans hc
  rcases hor with h|⟨h,k⟩
  · have H := pair_triangle hb hc hd hq hr
    rw [h] at H
    linarith [sign_triangle ha ((abs_neg _).le.trans hcu) he,
      sign_cost ha hb hp, sign_cost hd he hs]
  · have H := pair_triangle ha hb hc hp hq
    have J := pair_triangle hc hd he hr hs
    rw [h] at H
    rw [k] at J
    linarith [sign_triangle ha hcu he, sign_cost hb hd ((abs_neg _).le.trans hu)]

end
end RealProfiles
end
