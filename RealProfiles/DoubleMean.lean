module

public import RealProfiles.Double

/-! # A global estimate for the doubling error -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
variable {f g : K → ℝ}
variable [PreconnectedSpace K]

variable [DivisibleBy K ℤ]

omit [SecondCountableTopology K] [PreconnectedSpace K] [IsProbabilityMeasure μ] in
theorem double_preserving : MeasurePreserving (fun x : K => x+x) μ μ := by
  let q : K →+ K := {toFun := fun x => x+x
                     map_zero' := zero_add _
                     map_add' := fun _ _ => by abel}
  exact AddMonoidHom.measurePreserving (f:=q) (continuous_id.add continuous_id) halve rfl

omit [PreconnectedSpace K] [DivisibleBy K ℤ] in
theorem cap_average (hf : profile f) :
    2 * cap μ (fun t => 1-corr μ f f t) 1 1 =
      (∫ t, |corr μ f f t| ∂μ)+(∫ x, f x ∂μ)^2 := by
  have hc := corr_profile (μ:=μ) hf
  unfold cap
  simp_rw [pow_one,sub_sub_cancel]
  rw [← integral_const_mul, pow_two (∫ x, f x ∂μ), ← corr_mean hf hf, ← integral_add hc.absval.int hc.int]
  apply integral_congr_ae
  filter_upwards with t
  rcases le_total 0 (corr μ f f t) with h|h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring
omit [PreconnectedSpace K] in
theorem doubling_average (hf : profile f) :
    (∫ t, doubling μ f t ∂μ) =
      1 + 3*(∫ x, f x ∂μ)^2 - 4*cap μ (fun t => 1-corr μ f f t) 1 1 := by
  have hc := corr_profile (μ:=μ) hf
  have hh : Integrable (fun t => corr μ f f (t+t)) μ := (hc.comp (double_preserving (μ:=μ)).measurable).int
  have hi : Integrable (fun t => 1+corr μ f f (t+t)) μ := (integrable_const _).add hh
  have ht : (∫ t, corr μ f f (t+t) ∂μ) = ∫ t, corr μ f f t ∂μ :=
    transport double_preserving hc.1
  unfold doubling
  rw [integral_sub hi (hc.absval.int.const_mul _), integral_add (integrable_const _) hh,
    ht, integral_const, probReal_univ, one_smul, integral_const_mul, corr_mean hf hf]
  linarith [cap_average (μ:=μ) hf]

theorem doubling_mean_bound (hf : profile f) (ha : |∫ x, f x ∂μ| ≤ 1/2) :
    (∫ t, doubling μ f t ∂μ) ≤ 3*(∫ x, f x ∂μ)^2 + 6*loss μ f := by
  have hu := prefix_law (μ:=μ) hf (s:=1) zero_le_one (by linarith)
  rw [doubling_average hf]
  linarith

end
end RealProfiles
end
