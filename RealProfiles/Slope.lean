module

public import RealProfiles.Balls
public import RealProfiles.Mesh

/-! # From sublevel growth to a comparison on every scale -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {D : K → ℝ} {s t v : ℝ}
theorem cap_tangent (hm : Measurable D) (hd : ∀ x, 0 ≤ D x) (h : s ≤ t) :
    cap μ D 1 s + (t-s)*ballMass μ D s ≤ cap μ D 1 t := by
  have ha : MeasurableSet {x | D x ≤ s} := measurableSet_le hm measurable_const
  have hi : Integrable ({x | D x ≤ s}.indicator (1: K → ℝ)) μ := (integrable_const _).indicator ha
  unfold cap ballMass
  rw [← integral_indicator_one ha, ← integral_const_mul,
    ← integral_add (cap_int hm hd s 1) (hi.const_mul (t-s))]
  apply integral_mono ((cap_int hm hd s 1).add
    (hi.const_mul (t-s))) (cap_int hm hd t 1)
  intro x
  simp only [Pi.add_apply, pow_one]
  by_cases he : D x ≤ s
  · simp [Set.indicator, he,
      max_eq_left (sub_nonneg.mpr (he.trans h))]
  · simp [Set.indicator, he, max_eq_right (sub_nonpos.mpr (le_of_not_ge he))]

/-- Quadratic comparison for the first cap. -/
theorem first_cap (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < t → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    t^2 * cap μ D 1 s ≤ s^2 * cap μ D 1 t := by
  apply quadratic_growth hs ht
  intro v hv hvt w hw _
  have hv₀ := hs.trans hv
  have hw₀ := sub_nonneg.mpr hw
  linear_combination (w-v) * H v hv₀ hvt + v * cap_tangent (μ:=μ) hm hd hw

end
end RealProfiles
end
