module

public import RealProfiles.Steps
public import RealProfiles.Factor

/-! # An explicit obstruction on the original probability space -/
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
variable [PreconnectedSpace K] [DivisibleBy K ℤ]

omit [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
 [SecondCountableTopology K] [PreconnectedSpace K] [DivisibleBy K ℤ] [BorelSpace K]
 [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem projected_mean (h : projects ν μ ψ A f) : (∫ x, A x ∂ν) = ∫ y, f y ∂μ := by
  simpa using h (fun _ => 1) ⟨measurable_const,by simp⟩

/-- Explicit one-step obstruction. The factor may be any compact connected
abelian rotation factor with surjective integer multiplications. -/
theorem obstruction (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ (stepPair T F) f) :
    1/25000 ≤ envelope (lag ν T F) - U2 μ f + (lag ν T F)^2 +
      (lag ν (T ∘ T) F)^2 + (lag ν ((T ∘ T) ∘ (T ∘ T)) F)^2 := by
  have hh : lag ν T F = ∫ y, f y ∂μ := projected_mean h
  have hq' : ∀ᵐ x ∂ν, ψ ((T ∘ T) x) = ψ x + (t+t) := by
    filter_upwards [hq,ht.quasiMeasurePreserving.ae hq] with x h₀ h₁
    simp only [Function.comp_apply,h₁,h₀,add_assoc]
  have hg := ha.paired ht.measurable
  have h₁ := projected_correlation ht hp hq hg hf h
  have h₂ := projected_correlation (ht.comp ht) hp hq' hg hf h
  have h₃ := lag_two ht ha
  have h₄ := lag_four ht ha
  rw [hh]
  apply derivative_gap hf t
  · have hl := abs_sub_le (corr μ f f t) (lag ν T (stepPair T F)) (lag ν (T ∘ T) F)
    rw [abs_sub_comm (corr μ f f t) (lag ν T (stepPair T F))] at hl
    linarith [abs_sub_abs_le_abs_sub (corr μ f f t) (lag ν (T ∘ T) F)]
  · linarith [(abs_le.mp h₂).2, (energy_range (μ:=ν) hg).2]

end
end RealProfiles
end
