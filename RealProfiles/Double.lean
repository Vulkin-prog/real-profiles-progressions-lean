module

public import RealProfiles.Law

/-! # The doubling defect and its control by one correlation cap -/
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
omit [CompactSpace K] [SecondCountableTopology K] [IsProbabilityMeasure μ] in
theorem corr_neg (_hf : profile f) (x : K) : corr μ f f (-x) = corr μ f f x := by
  unfold corr
  rw [← integral_add_right_eq_self (fun u => f u * f (u + -x)) x]
  simp [mul_comm]

omit [CompactSpace K] in
theorem doubling_nonneg (hf : profile f) (x : K) : 0 ≤ doubling μ f x := by
  obtain ⟨a,ha,h⟩ := choose_spin (corr μ f f x)
  have ht := corr_triangle (μ:=μ) hf (hf.times ha.le) hf x x
  unfold corr at ht h
  simp_rw [show ∀ u v : ℝ, u*(a*v) = a*(u*v) by intro _ _; ring,
    mul_assoc a, integral_const_mul] at ht
  rw [h] at ht
  unfold doubling corr
  linarith

omit [CompactSpace K] in
theorem doubling_slope (hf : profile f) (t v : K) :
    doubling μ f t - 4*(1-corr μ f f v) ≤ doubling μ f (t+v) := by
  have ha := corr_abs_triangle (μ:=μ) hf hf hf (t+v) (-v)
  rw [add_neg_cancel_right, corr_neg hf] at ha
  have hb := corr_triangle (μ:=μ) hf hf hf (t+t) (v+v)
  rw [show t+t+(v+v)=t+v+(t+v) by abel] at hb
  unfold doubling
  linarith [le_abs_self (corr μ f f v), corr_triangle (μ:=μ) hf hf hf v v]

theorem doubling_int (hf : profile f) : Integrable (doubling μ f) μ := by
  have hc := corr_profile (μ:=μ) hf
  exact ((integrable_const _).add (hc.comp (measurable_id.add measurable_id)).int).sub
    (hc.absval.int.const_mul _)

/-- A point with doubling defect at least 4s costs at least four times
the first signed cap at s, after integration over all translates. -/
theorem doubling_cost (hf : profile f) (t : K) {s : ℝ} (hs : 4*s ≤ doubling μ f t) :
    4*cap μ (fun u => 1-corr μ f f u) 1 s ≤ ∫ u, doubling μ f u ∂μ := by
  have hc := corr_profile (μ:=μ) hf
  have hi := cap_int (μ:=μ) (D:=fun u => 1-corr μ f f u)
    (measurable_const.sub hc.1)
    (fun u => sub_nonneg.mpr ((le_abs_self _).trans (hc.2 u))) s 1
  have hh : Integrable (fun u => doubling μ f (t+u)) μ :=
    (measurePreserving_add_left μ t).integrable_comp_of_integrable (doubling_int hf)
  unfold cap
  rw [← integral_add_left_eq_self (doubling μ f) t, ← integral_const_mul]
  apply integral_mono (hi.const_mul 4) hh
  intro u
  simp only [pow_one]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4), mul_zero]
  exact max_le (by linarith [doubling_slope (μ:=μ) hf t u]) (doubling_nonneg hf _)

end
end RealProfiles
end
