module

public import RealProfiles.Parameters

/-! # Signed correlation edges, centring and first moment -/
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
omit [CompactSpace K] in
theorem signed_edges (hf : profile f) (x : K) :
    max (2*(1-|∫ y, f y ∂μ|) - (1-corr μ f f x)) 0 =
      corr μ f f x - (2*|∫ y, f y ∂μ|-1) := by
  rw [max_eq_left (by linarith [corr_lower (μ:=μ) hf x])]
  ring

theorem signed_first (hf : profile f) :
    cap μ (fun x => 1-corr μ f f x) 1 (2*(1-|∫ y, f y ∂μ|)) =
      (2*(1-|∫ y, f y ∂μ|))^2/4 := by
  have hc := corr_profile (μ:=μ) hf
  unfold cap
  simp_rw [pow_one, signed_edges hf]
  rw [integral_sub hc.int (integrable_const _), corr_mean hf hf, integral_const, probReal_univ,
    one_smul]
  nlinarith [sq_abs (∫ y, f y ∂μ)]

end
end RealProfiles
end
