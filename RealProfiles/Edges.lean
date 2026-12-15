module

public import RealProfiles.Moment
public import RealProfiles.Bounds

/-! # Handling saturation by a zero or a mean constraint -/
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

variable {D : K → ℝ} {v t : ℝ}
omit [CompactSpace K] [PreconnectedSpace K] [SecondCountableTopology K]
    [IsTopologicalAddGroup K] in
theorem ball_not_full (hc : Continuous D) {x : K} (hx : v < D x) :
    ballMass μ D v < 1 := by
  have ho : IsOpen {x | D x ≤ v}ᶜ := (isClosed_le hc continuous_const).isOpen_compl
  have hp : 0 < μ.real {x | D x ≤ v}ᶜ :=
    ENNReal.toReal_pos (ho.measure_pos μ ⟨x,not_le.mpr hx⟩).ne' (measure_ne_top _ _)
  rw [measureReal_compl (measurableSet_le hc.measurable measurable_const), probReal_univ] at hp
  exact sub_pos.mp hp

theorem growth_at_mean (hc : Continuous D) (hd : ∀ x, 0 ≤ D x)
    (ht : ∀ x y, D (x+y) ≤ D x+D y) (hv : 0 ≤ v)
    (he : v ≤ 2 * ∫ x, D x ∂μ) :
    2 * cap μ D 1 v ≤ v * ballMass μ D v := by
  by_cases h : ∀ x, D x ≤ v
  · have hb : ballMass μ D v = 1 := by
      simp [ballMass, show {x | D x ≤ v} = Set.univ from Set.eq_univ_of_forall h]
    rw [hb, cap]
    simp_rw [pow_one, max_eq_left (sub_nonneg.mpr (h _))]
    rw [integral_sub (integrable_const _)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), integral_const,
      probReal_univ, one_smul]
    linarith
  push Not at h
  obtain ⟨x,hx⟩ := h
  exact ball_growth hc.measurable hd ht hv (ball_not_full hc hx)

/-- Prefix estimate for the unsigned distance. -/
theorem absolute_growth (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    (v : ℝ) (hv : 0 ≤ v) (hu : v < 1) :
    2 * cap μ (fun t => 1-|corr μ f f t|) 1 v ≤ v * ballMass μ (fun t => 1-|corr μ f f t|) v := by
  have hc := corr_continuous (μ:=μ) hf hf
  obtain ⟨t,ht⟩ := hits_average (μ:=μ) hc
  rw [corr_mean hf hf, hz, zero_mul] at ht
  apply ball_growth (continuous_const.sub hc.abs).measurable
    (fun x => sub_nonneg.mpr (corr_unit hf hf x)) (absolute_triangle hf) hv
  apply ball_not_full (continuous_const.sub hc.abs) (x:=t)
  simpa [ht] using hu

/-- The signed version has the full required range even when a ball fills the group. -/
theorem signed_growth (hf : profile f)
    (v : ℝ) (hv : 0 ≤ v) (hu : v < 2*(1-|∫ x, f x ∂μ|)) :
    2 * cap μ (fun t => 1-corr μ f f t) 1 v ≤ v * ballMass μ (fun t => 1-corr μ f f t) v := by
  apply growth_at_mean (continuous_const.sub (corr_continuous hf hf))
    (fun x => sub_nonneg.mpr ((le_abs_self _).trans (corr_unit hf hf x))) (signed_triangle hf) hv
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) (corr_profile (μ:=μ) hf).int, integral_const,
    probReal_univ,one_smul,corr_mean hf hf]
  nlinarith [hf.range (m:=μ), sq_abs (∫ x, f x ∂μ), abs_nonneg (∫ x, f x ∂μ)]

end
end RealProfiles
end
