module

public import RealProfiles.Aggregate

/-! # Real U³ on a compact connected abelian group with two explicit remainders -/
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

/-- Eighth power on the compact model, with a cubic penalty for lost derivative
energy and a fourth-order penalty weighted by the horizontal fourth moment. -/
theorem sharp_U3 (hf : profile f) (hz : ∫ x, f x ∂μ = 0) :
    U3 μ f + (1-(energy μ f)^2)^3/6 + 2*(1-energy μ f)^4 * U2 μ f ≤ 1/3 := by
  have hd : profile (fun t => energy μ (fold t f)) := derivative_profile hf
  have h := aggregate (μ:=μ) (cube_profile (μ:=μ) hf) (corr_profile (μ:=μ) hf) hd
    (fun t => sharp_U2 (μ:=μ) (hf.folded t))
  rw [derivative_mean hf] at h
  change U3 μ f + _ ≤ 1/3 - 2 * U2 μ f + _ at h
  linarith [absolute_third hf hz]

/-- The numerical assertion of Theorem 2.1 on the compact model. -/
theorem third_bound (hf : profile f) (hz : ∫ x, f x ∂μ = 0) : U3 μ f ≤ 1/3 := by
  have h := energy_range (μ:=μ) hf
  have he : 0 ≤ U2 μ f := (energy_range (μ:=μ) (corr_profile hf)).1
  have ha : 0 ≤ 1-(energy μ f)^2 := by nlinarith [h.1,h.2]
  exact le_trans (le_add_of_nonneg_right (b:= (1-(energy μ f)^2)^3/6) (by positivity))
    (le_trans (le_add_of_nonneg_right (b:= 2*(1-energy μ f)^4 * U2 μ f) (by positivity))
    (sharp_U3 hf hz))

theorem energy_eq (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    (he : U3 μ f = 1/3) : energy μ f = 1 := by
  have h := energy_range (μ:=μ) hf
  apply h.2.eq_of_not_lt
  intro hlt
  have ht : 0 < 1-(energy μ f)^2 := by nlinarith [h.1]
  have h₂ : 0 ≤ U2 μ f := (energy_range (μ:=μ) (corr_profile hf)).1
  have hp : 0 ≤ 2*(1-energy μ f)^4 * U2 μ f := by positivity
  linarith [sharp_U3 hf hz, pow_pos ht 3]

end
end RealProfiles
end
