module

public import RealProfiles.Prefix

/-! # A quantitative law for a real U² near-extremiser -/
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

/-- Deficit in the fourth power relative to the sharp mean-sensitive value. -/
def loss {K : Type} [AddCommGroup K] [MeasurableSpace K] (μ : Measure K) (f : K → ℝ) :=
  envelope (∫ x, f x ∂μ) - U2 μ f

/-- Prefix control at every level, linear in the deficit. -/
theorem prefix_law (hf : profile f) {s : ℝ} (hs : 0 ≤ s)
    (ht : s ≤ 2*(1-|∫ x, f x ∂μ|)) :
    s^3 ≤ 6 * loss μ f + 4*s*cap μ (fun t => 1-corr μ f f t) 1 s := by
  have hc := corr_profile (μ:=μ) hf
  have h := prefix_cost (μ:=μ) (D:=fun t => 1-corr μ f f t)
    (measurable_const.sub hc.1) (fun t => sub_nonneg.mpr ((le_abs_self _).trans (hc.2 t)))
    (signed_growth hf) hs ht (signed_first hf)
  unfold cap at h ⊢
  simp_rw [signed_edges hf] at h
  rw [shifted_square hc, corr_mean hf hf, ← pow_two, ← sq_abs (∫ x, f x ∂μ)] at h
  unfold loss U2 envelope
  rw [← sq_abs (∫ x, f x ∂μ)]
  linarith

/-- A short proof of the exact signed correlation law at every positive scale.
Here the moment at a threshold s is s²/4. -/
theorem exact_law (hf : profile f) (hz : loss μ f = 0) {s : ℝ} (hs : 0 < s)
    (ht : s ≤ 2*(1-|∫ x, f x ∂μ|)) :
    cap μ (fun t => 1-corr μ f f t) 1 s = s^2/4 := by
  have hc := corr_profile (μ:=μ) hf
  have h := first_cap (μ:=μ) (D:=fun t => 1-corr μ f f t)
    (measurable_const.sub hc.1) (fun t => sub_nonneg.mpr ((le_abs_self _).trans (hc.2 t)))
    (signed_growth hf) hs.le ht
  rw [signed_first hf] at h
  apply le_antisymm
  · apply le_of_mul_le_mul_left _ (pow_pos (hs.trans_le ht) 2)
    exact h.trans_eq (by ring)
  · apply le_of_mul_le_mul_left _ hs
    linarith [prefix_law hf hs.le ht]

end
end RealProfiles
end
