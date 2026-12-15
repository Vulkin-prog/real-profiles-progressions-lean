module

public import RealProfiles.Consequences

/-! # Second seminorm on the original space, with a remainder -/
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
variable [PreconnectedSpace K]
/-- The fourth power in the second recursion equals the fourth power on the
factor. This includes a cubic penalty in Lemma 2.3. -/
theorem second_recursion [DivisibleBy K ℤ] {t : K}
    (ht : MeasurePreserving T ν ν) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ F f) (hd : DenseRange fun i : ℕ => i • t)
    (hs : hasSpectrum ν μ T t F f) :
    Tendsto (av (fun i => (lag ν (T^[i]) F)^2)) atTop (𝓝 (U2 μ f)) ∧
    U2 μ f + (1-energy μ f)^3/6 ≤ envelope (∫ x, F x ∂ν) := by
  refine ⟨?_,by rw [projected_mean h];exact sharp_U2 hf⟩
  have ha' (i : ℕ) : |lag ν (T^[i]) F| ≤ 1 := (ha.paired (ht.iterate i).measurable).range
  have hu := powers (μ:=μ) hd (corr_continuous hf hf) (corr_profile (μ:=μ) hf)
    ha' (spectral_zero hs) one_pos (p:=2) (by decide)
  simpa only [one_mul,sq_abs,U2,energy] using hu

/-- Equality at the second envelope already forces the original profile
to be exactly the lift of a sign. -/
theorem second_sign (hp : MeasurePreserving ψ ν μ) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ F f) (he : U2 μ f = envelope (∫ x, F x ∂ν)) :
    (∀ᵐ y ∂μ, |f y| = 1) ∧ (∀ᵐ x ∂ν, F x = f (ψ x)) := by
  rw [projected_mean h] at he
  have hm : energy μ f = 1 := by
    apply (energy_range hf).2.eq_of_not_lt
    intro hlt
    linarith [pow_pos (sub_pos.mpr hlt) 3,sharp_U2 (μ:=μ) hf]
  refine ⟨sign_ae hf hm,?_⟩
  have hi := (square_error hp ha hf h).1
  have hn : 0 ≤ (fun x => (F x-f (ψ x))^2) := fun _ => sq_nonneg _
  have hv : (∫ x, (F x-f (ψ x))^2 ∂ν) = 0 :=
    le_antisymm ((distance_bound hp ha hf h).trans (by rw [hm];norm_num)) (integral_nonneg hn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hv] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end
end RealProfiles
end
