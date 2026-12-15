module

public import RealProfiles.Residual
public import RealProfiles.Quantitative

/-! # Concentration on the compact factor with explicit constants -/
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

/-- With a dense rotation and the mean-square spectral remainder, the
Kronecker concentration has an explicit modulus. The limit L is the
eighth power computed from the projected derivatives. -/
theorem horizontal {G : ℕ → K → ℝ} {L : ℝ}
    (ht : MeasurePreserving T ν ν) (hp : MeasurePreserving ψ ν μ)
    (hq : ∀ᵐ x ∂ν, ψ (T x) = ψ x + t)
    (ha : profile F) (hz : ∫ x, F x ∂ν = 0) (hf : profile f)
    (h : projects ν μ ψ F f)
    (hg : ∀ i, profile (G i)) (hi : ∀ i, projects ν μ ψ (stepPair (T^[i]) F) (G i))
    (hd : DenseRange fun i : ℕ => i • t)
    (hw : Tendsto (av (fun i => (lag ν (T^[i]) F-corr μ f f (i • t))^2)) atTop (𝓝 0))
    (hL : Tendsto (av (fun i => U2 μ (G i))) atTop (𝓝 L)) :
    L + 2*(1-energy μ f)^4 * U2 μ f ≤ 1/3 ∧
    1/25000 ≤ 1/3-L+3*U2 μ f ∧ (1-energy μ f)^4 ≤ 62500*(1/3-L) ∧
    L ≤ 1/3-2*U2 μ f+8/3*(∫ x, |corr μ f f x|^3 ∂μ) := by
  have ha' (i : ℕ) : |lag ν (T^[i]) F| ≤ 1 :=
    (ha.paired (ht.iterate i).measurable).range
  have h₂ (k : ℕ) (hk : 0 < k) :
      Tendsto (av (fun i => (lag ν (T^[k*i]) F)^2)) atTop (𝓝 (U2 μ f)) := by
    simpa only [sq_abs,U2,energy] using
      powers hd (corr_continuous hf hf) (corr_profile (μ:=μ) hf) ha' hw hk (p:=2) (by decide)
  have h₃ : Tendsto (av (fun i => |lag ν (T^[i]) F|^3)) atTop
      (𝓝 (∫ x, |corr μ f f x|^3 ∂μ)) := by
    simpa only [one_mul] using
      powers hd (corr_continuous hf hf) (corr_profile (μ:=μ) hf) ha' hw one_pos (p:=3) le_rfl
  obtain ⟨h₄,h₅,h₆⟩ := with_moments ht hp hq ha hz hf h hg hi h₂ h₃ hL
  refine ⟨h₄,h₅,h₆,?_⟩
  let a := fun i => lag ν (T^[i]) F
  have hu : ∀ i, U2 μ (G i) ≤ envelope (a i) := by
    intro i
    have hm : a i = ∫ y, G i y ∂μ := projected_mean (hi i)
    rw [hm]
    exact mean_U2 (hg i)
  have hv : Tendsto (av (fun i => a i^2)) atTop (𝓝 (U2 μ f)) := by simpa [a] using h₂ 1 one_pos
  refine le_of_tendsto_of_tendsto hL ?_ (Eventually.of_forall (av_le hu))
  refine ((tendsto_const_nhds (x:=(1/3:ℝ)) |>.sub (hv.const_mul 2)).add
    (h₃.const_mul (8/3))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  simp only [a,envelope,av_add,av_sub,av_mul,av_const _ hn]

end
end RealProfiles
end
