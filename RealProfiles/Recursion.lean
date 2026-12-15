module

public import RealProfiles.Wiener
public import RealProfiles.LimitLaw

/-! # An estimate for the Host–Kra recursion with the spectral representation as input -/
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

/-- The spectral theorem input on the orthogonal complement of the
rotation factor, stated as the existence of an atomless residual measure. -/
def hasSpectrum {K X : Type} [AddCommGroup K] [MeasurableSpace K] [MeasurableSpace X]
    (ν : Measure X) (μ : Measure K) (T : X → X) (t : K) (A : X → ℝ) (f : K → ℝ) :=
  ∃ σ : Measure Circle, IsFiniteMeasure σ ∧ (∀ z, σ {z} = 0) ∧ ∀ i : ℕ,
    ((lag ν (T^[i]) A-corr μ f f (i • t) : ℝ) : ℂ) = ∫ z : Circle, (z:ℂ)^i ∂σ

/-- The literal iterated limit in the real Host–Kra recursion for U³
to the eighth power, using only positive indices. -/
def hasCubicMean {X : Type} [MeasurableSpace X] (ν : Measure X)
    (T : X → X) (F : X → ℝ) (L : ℝ) :=
  ∃ b : ℕ → ℝ, (∀ i, Tendsto (av (fun j =>
      (lag ν (T^[j]) (stepPair (T^[i]) F))^2)) atTop (𝓝 (b i))) ∧
    Tendsto (av b) atTop (𝓝 L)

omit [TopologicalSpace K] [IsTopologicalAddGroup K]
 [CompactSpace K] [SecondCountableTopology K] [PreconnectedSpace K]
 [DivisibleBy K ℤ] [BorelSpace K] [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
 [IsProbabilityMeasure ν] in
theorem spectral_zero (hs : hasSpectrum ν μ T t F f) :
    Tendsto (av (fun i => (lag ν (T^[i]) F-corr μ f f (i • t))^2)) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hz,he⟩ := hs
  exact wiener hz he

/-- Numerical bound and quantitative concentration in the Host–Kra
normalisation. Assumptions on the factor and the spectrum are explicit. -/
theorem recursive_bound {G : ℕ → K → ℝ} {L : ℝ}
    (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t)
    (ha : profile F) (hz : ∫ x, F x ∂ν = 0) (hf : profile f)
    (h : projects ν μ ψ F f)
    (hg : ∀ i, profile (G i)) (hi : ∀ i, projects ν μ ψ (stepPair (T^[i]) F) (G i))
    (hd : DenseRange fun i : ℕ => i • t)
    (hs : hasSpectrum ν μ T t F f)
    (hs' : ∀ i, hasSpectrum ν μ T t (stepPair (T^[i]) F) (G i))
    (hL : hasCubicMean ν T F L) :
    L + 2*(1-energy μ f)^4 * U2 μ f ≤ 1/3 ∧
    1/25000 ≤ 1/3-L+3*U2 μ f ∧ (1-energy μ f)^4 ≤ 62500*(1/3-L) ∧
    L ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ) := by
  apply horizontal ht hp hq ha hz hf h hg hi hd (spectral_zero hs)
  obtain ⟨b,hb,hL⟩ := hL
  have he (i : ℕ) : b i = U2 μ (G i) := by
    have ha' (j : ℕ) : |lag ν (T^[j]) (stepPair (T^[i]) F)| ≤ 1 :=
      ((ha.paired (ht.iterate i).measurable).paired (ht.iterate j).measurable).range
    have hv := powers (μ:=μ) hd (corr_continuous (hg i) (hg i)) (corr_profile (μ:=μ) (hg i)) ha'
      (spectral_zero (hs' i)) one_pos (p:=2) (by decide)
    apply tendsto_nhds_unique (hb i)
    simpa only [one_mul,sq_abs,U2,energy] using hv
  rwa [← funext he]

end
end RealProfiles
end
