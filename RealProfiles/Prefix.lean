module

public import RealProfiles.Main

/-! # Tracking the exact contribution lost on a prefix -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {D : K → ℝ} {s t v : ℝ}
/-- Every prefix of the distribution controls the endpoint deficit. -/
theorem prefix_cost (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ u, 0 ≤ u → u < t → 2 * cap μ D 1 u ≤ u * ballMass μ D u)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (he : cap μ D 1 t = t^2/4) :
    6 * cap μ D 2 t + s^3 ≤ t^3 + 4*s*cap μ D 1 s := by
  have h0 := hs.trans hst
  rcases h0.eq_or_lt with h|h
  · have h' : s = 0 := by linarith
    rw [← h,h',cap_empty hd (by decide : (2:ℕ) ≠ 0)]
    norm_num
  have hb := cap_gap (μ:=μ) hm hd (t:=s) (fun u hu hv => H u hu (hv.trans_le hst))
    hs (s:=0) ⟨le_rfl,zero_le_one⟩ (fun x => by simpa using hd x) (n:=1) le_rfl
  have hi : IntervalIntegrable (cap μ D 1) volume s t := (cap_mono hm hd 1).intervalIntegrable
  have hj : IntervalIntegrable (fun u : ℝ => u^2/4) volume s t :=
    (show Continuous (fun u : ℝ => u^2/4) by fun_prop).intervalIntegrable _ _
  have hu := intervalIntegral.integral_mono_on hst hi hj (fun x hx => by
    have hh := first_cap (μ:=μ) hm hd H (hs.trans hx.1) hx.2
    rw [he] at hh
    apply le_of_mul_le_mul_left _ (pow_pos h 2)
    exact hh.trans_eq (by ring))
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (a:=0) (cap_mono hm hd 1).intervalIntegrable hi
  rw [cap_integral hm hd one_ne_zero hs, cap_integral hm hd one_ne_zero h.le] at ha
  rw [intervalIntegral.integral_div, integral_pow] at hu
  norm_num at hb hu ha
  linarith

end
end RealProfiles
end
