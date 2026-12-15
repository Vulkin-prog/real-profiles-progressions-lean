module

public import RealProfiles.Passing

/-! # The obstruction summed over all derivatives -/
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

omit [MeasurableSpace K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [SecondCountableTopology K]
 [BorelSpace K] [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
 [PreconnectedSpace K] [DivisibleBy K ℤ] [IsProbabilityMeasure ν] in
theorem intertwines (ht : MeasurePreserving T ν ν) (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t) (i : ℕ) :
    ∀ᵐ x ∂ν, ψ (T^[i] x) = ψ x + i • t := by
  induction i with
  | zero => simp
  | succ i ih =>
    filter_upwards [ih,(ht.iterate i).quasiMeasurePreserving.ae hq] with x hx hy
    rw [Function.iterate_succ_apply',hy,hx,succ_nsmul,add_assoc]

theorem with_moments {G : ℕ → K → ℝ} {L : ℝ}
    (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t)
    (ha : profile F) (hz : ∫ x, F x ∂ν = 0) (hf : profile f)
    (h : projects ν μ ψ F f)
    (hg : ∀ i, profile (G i)) (hi : ∀ i, projects ν μ ψ (stepPair (T^[i]) F) (G i))
    (h₂ : ∀ k : ℕ, 0 < k →
      Tendsto (av (fun i => (lag ν (T^[k*i]) F)^2)) atTop (𝓝 (U2 μ f)))
    (h₃ : Tendsto (av (fun i => |lag ν (T^[i]) F|^3)) atTop
      (𝓝 (∫ x, |corr μ f f x|^3 ∂μ)))
    (hL : Tendsto (av (fun i => U2 μ (G i))) atTop (𝓝 L)) :
    L + 2*(1-energy μ f)^4 * U2 μ f ≤ 1/3 ∧
    1/25000 ≤ 1/3-L+3*U2 μ f ∧ (1-energy μ f)^4 ≤ 62500*(1/3-L) := by
  have h₀ : (∫ x, f x ∂μ) = 0 := (projected_mean h).symm.trans hz
  have hb := energy_range (μ:=μ) hf
  have hs : (1-energy μ f)^4 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,pow_le_one₀ (by linarith [hb.2]) (by linarith [hb.1])⟩
  refine passage (a:=fun i => lag ν (T^[i]) F) hs
    (energy_range (μ:=μ) (corr_profile (μ:=μ) hf)).1 (absolute_third hf h₀) ?_ ?_ h₂ h₃ hL
  · intro i
    have hm : lag ν (T^[i]) F = ∫ y, G i y ∂μ := projected_mean (hi i)
    rw [hm]
    exact mean_U2 (hg i)
  · intro i
    have h₁ : T^[2*i] = T^[i] ∘ T^[i] := by rw [two_mul,Function.iterate_add]
    have h₂' : T^[4*i] = T^[2*i] ∘ T^[2*i] := by
      rw [show 4*i = 2*i+2*i by omega,Function.iterate_add]
    rw [h₂',h₁]
    exact obstruction (ht.iterate i) hp (intertwines ht hq i) ha (hg i) (hi i)

end
end RealProfiles
end
