module

public import RealProfiles.SharpSquare

/-! # All-power tail comparisons and stability for a centred real profile -/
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

/-- Upper tails with the power p in place of the square in Lemma 2.2. -/
theorem upper_tails (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    {a : ℝ} (ha : a ∈ Set.Icc 0 1) {p : ℕ} (hp : 1 ≤ p) :
    (∫ t, max (|corr μ f f t|-a) 0 ^ p ∂μ) ≤
      (1-a)^(p+1) * ∫ t, |corr μ f f t|^p ∂μ := by
  have hc := corr_profile (μ:=μ) hf
  have h := cap_scale (μ:=μ) (D:=fun t => 1-|corr μ f f t|)
    (measurable_const.sub hc.absval.1) (fun t => sub_nonneg.mpr (hc.2 t))
    (absolute_growth hf hz)
    ⟨sub_nonneg.mpr ha.2,sub_le_self 1 ha.1⟩ ⟨zero_le_one,le_rfl⟩ hp
  unfold cap at h
  simp_rw [mul_one, sub_sub_cancel, max_eq_left (abs_nonneg (_:ℝ)),
    show ∀ u : ℝ, 1-a-(1-u) = u-a from by intro u; ring] at h
  exact h

/-- Moment ratios have a strict penalty whenever the profile loses energy. -/
theorem absolute_moments (hf : profile f) (hz : ∫ x, f x ∂μ = 0)
    {p : ℕ} (hp : 1 ≤ p) :
    (∫ t, |corr μ f f t|^(p+1) ∂μ) / (p+1:ℝ) ≤
      (1-(1-energy μ f)^(p+2))/(p+2:ℝ) * ∫ t, |corr μ f f t|^p ∂μ := by
  have hc := corr_profile (μ:=μ) hf
  have hr := energy_range (μ:=μ) hf
  have h := cap_gap (μ:=μ) (D:=fun t => 1-|corr μ f f t|)
    (measurable_const.sub hc.absval.1) (fun t => sub_nonneg.mpr (hc.2 t))
    (absolute_growth hf hz) zero_le_one
    ⟨sub_nonneg.mpr hr.2,sub_le_self 1 hr.1⟩ (fun t => by
      rw [mul_one]; exact sub_le_sub le_rfl (corr_upper hf t)) hp
  simpa only [cap, sub_sub_cancel, max_eq_left (abs_nonneg (_:ℝ)), one_mul] using h

theorem absolute_third (hf : profile f) (hz : ∫ x, f x ∂μ = 0) :
    (∫ t, |corr μ f f t|^3 ∂μ) ≤ 3/4*(1-(1-energy μ f)^4)*U2 μ f := by
  have h := absolute_moments hf hz (p:=2) (by decide)
  simp only [sq_abs] at h
  norm_num at h
  unfold U2 energy
  unfold energy at h
  linarith

end
end RealProfiles
end
