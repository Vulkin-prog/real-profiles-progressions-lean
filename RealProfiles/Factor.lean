module

public import RealProfiles.Projection

/-! # Transport of projected correlations to the compact factor -/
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

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {T : X → X} {A B F : X → ℝ}
variable {ψ : X → K} {t : K}
omit [CompactSpace K] [IsProbabilityMeasure μ] in
theorem projected_correlation (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t) (ha : profile A) (hf : profile f)
    (h : projects ν μ ψ A f) :
    |lag ν T A - corr μ f f t| ≤ energy ν A-energy μ f := by
  let B := fun x => f (ψ x)
  have hb : profile B := hf.comp hp.measurable
  have e : energy ν B = energy μ f := transport hp hf.sq.1
  have l : lag ν T B = corr μ f f t := by
    refine Eq.trans ?_ (transport hp (hf.mul (hf.shift t)).1)
    apply integral_congr_ae
    filter_upwards [hq] with x hx
    simp only [B,hx]
  rw [← e, ← l]
  apply residual_bound ht ha hb
  · rw [e]
    simpa only [B,energy,pow_two] using h f hf
  · rw [l]
    refine Eq.trans ?_ (h _ (hf.shift t))
    apply integral_congr_ae
    filter_upwards [hq] with x hx
    simp only [B,hx]
  · rw [l, ← corr_neg hf t]
    refine Eq.trans ?_ (h _ (hf.shift (-t)))
    rw [← transport ht (ha.mul ((hf.shift (-t)).comp hp.measurable)).1]
    apply integral_congr_ae
    filter_upwards [hq] with x hx
    simp only [B,hx,add_neg_cancel_right,mul_comm]

end
end RealProfiles
end
