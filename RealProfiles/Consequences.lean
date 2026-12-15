module

public import RealProfiles.Concentration

/-! # Quantitative concentration, and consequences of attaining the bound -/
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

/-- Concentration on the rotation factor, including the vertical error
and a uniform-in-model estimate for each interior tail. -/
theorem concentration {G : ℕ → K → ℝ} {L : ℝ}
    (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t)
    (ha : profile F) (hz : ∫ x, F x ∂ν = 0) (hf : profile f)
    (h : projects ν μ ψ F f)
    (hg : ∀ i, profile (G i)) (hi : ∀ i, projects ν μ ψ (stepPair (T^[i]) F) (G i))
    (hd : DenseRange fun i : ℕ => i • t)
    (hs : hasSpectrum ν μ T t F f)
    (hs' : ∀ i, hasSpectrum ν μ T t (stepPair (T^[i]) F) (G i))
    (hL : hasCubicMean ν T F L) :
    L ≤ 1/3 ∧ 1/25000 ≤ 1/3-L+3*U2 μ f ∧ (1-energy μ f)^4 ≤ 62500*(1/3-L) ∧
    (∫ x, (F x-f (ψ x))^2 ∂ν)^4 ≤ 62500*(1/3-L) ∧
    ∀ s u : ℝ, 0 < s → 0 < u → u ≤ s → s+u ≤ 1 →
      s*u^2 * |μ.real {x | 1-s ≤ |corr μ f f x|} - 3*s*U2 μ f| ≤
        s*u^3*U2 μ f+2*(1/3-L) := by
  obtain ⟨-,h₂,h₃,h₄⟩ := recursive_bound ht hp hq ha hz hf h hg hi hd hs hs' hL
  refine ⟨by linarith [show 0 ≤ (1-energy μ f)^4 by positivity],h₂,h₃,?_,
    fun _ _ h₅ h₆ h₇ h₈ => law_error hf ((projected_mean h).symm.trans hz) h₄ h₅ h₆ h₇ h₈⟩
  exact (pow_le_pow_left₀ (integral_nonneg (fun _ => sq_nonneg _))
    (distance_bound hp ha hf h) _).trans h₃

/-- Equality forces signs on the rotation factor, identifies the observable
with its lift, and identifies all interior tails of the autocorrelation law. -/
theorem extremal {G : ℕ → K → ℝ}
    (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t)
    (ha : profile F) (hz : ∫ x, F x ∂ν = 0) (hf : profile f)
    (h : projects ν μ ψ F f)
    (hg : ∀ i, profile (G i)) (hi : ∀ i, projects ν μ ψ (stepPair (T^[i]) F) (G i))
    (hd : DenseRange fun i : ℕ => i • t)
    (hs : hasSpectrum ν μ T t F f)
    (hs' : ∀ i, hasSpectrum ν μ T t (stepPair (T^[i]) F) (G i))
    (hL : hasCubicMean ν T F (1/3)) :
    (∀ᵐ y ∂μ, |f y| = 1) ∧ (∀ᵐ x ∂ν, F x = f (ψ x)) ∧
    1/75000 ≤ U2 μ f ∧ ∀ s : ℝ, 0 < s → s < 1 →
      μ.real {x | 1-s ≤ |corr μ f f x|} = 3*s*U2 μ f := by
  obtain ⟨-,h₂,h₃,h₄⟩ := recursive_bound ht hp hq ha hz hf h hg hi hd hs hs' hL
  have hm : energy μ f = 1 := by
    by_contra hm
    have hb := pow_pos (show 0 < 1-energy μ f from
      sub_pos.mpr (lt_of_le_of_ne (energy_range hf).2 hm)) 4
    linarith
  refine ⟨sign_ae hf hm,?_,by linarith,
    fun _ h₅ h₆ => law_exact hf ((projected_mean h).symm.trans hz) h₄ h₅ h₆⟩
  have hi := (square_error hp ha hf h).1
  have hn : 0 ≤ (fun x => (F x-f (ψ x))^2) := fun _ => sq_nonneg _
  have hv : (∫ x, (F x-f (ψ x))^2 ∂ν) = 0 :=
    le_antisymm ((distance_bound hp ha hf h).trans (by rw [hm];norm_num)) (integral_nonneg hn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hv] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end
end RealProfiles
end
