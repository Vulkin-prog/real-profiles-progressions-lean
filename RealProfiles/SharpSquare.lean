module

public import RealProfiles.Energy
public import RealProfiles.Mean

/-! # A mean-sensitive U² bound with a cubic penalty for the energy loss -/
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

/-- The sharp real fourth power bound with an additional cubic remainder.
No ordering by symmetric rearrangement is used. -/
theorem sharp_U2 (hf : profile f) :
    U2 μ f + (1-energy μ f)^3/6 ≤ envelope (∫ x, f x ∂μ) := by
  have hc := corr_profile (μ:=μ) hf
  have hl (x : K) : 1-energy μ f ≤ 1 - corr μ f f x :=
    sub_le_sub le_rfl ((le_abs_self _).trans (corr_upper hf x))
  have hp := sub_nonneg.mpr (energy_range (μ:=μ) hf).2
  have hu : 1-energy μ f ≤ 2*(1-|∫ y, f y ∂μ|) := by
    linarith [hl 0,corr_lower (μ:=μ) hf 0]
  have h := second_gap (μ:=μ) (D:=fun x => 1-corr μ f f x)
    (measurable_const.sub hc.1) (fun x => hp.trans (hl x))
    (signed_growth hf) ⟨hp,hu⟩ hl (signed_first hf)
  unfold cap at h
  simp_rw [signed_edges hf] at h
  rw [shifted_square hc, corr_mean hf hf] at h
  unfold envelope U2
  rw [← sq_abs (∫ x, f x ∂μ)]
  rw [← pow_two, ← sq_abs (∫ x, f x ∂μ)] at h
  linarith

/-- The mean-sensitive bound of Lemma 2.3 on the Kronecker factor. -/
theorem mean_U2 (hf : profile f) : U2 μ f ≤ envelope (∫ x, f x ∂μ) := by
  apply le_trans _ (sharp_U2 hf)
  have h := sub_nonneg.mpr (energy_range (μ:=μ) hf).2
  exact le_add_of_nonneg_right (by positivity)

end
end RealProfiles
end
