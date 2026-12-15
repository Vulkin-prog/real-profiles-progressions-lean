module

public import RealProfiles.Correlation

/-! # Connectedness gives a shift with exactly the mean overlap -/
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

omit [IsTopologicalAddGroup K] [SecondCountableTopology K] in
/-- The average value of a continuous real function is attained. -/
theorem hits_average {q : K → ℝ} (hq : Continuous q) : ∃ x, q x = ∫ u, q u ∂μ := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hq.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hq.continuousOn
  have h := hq.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace q)
  apply intermediate_value_univ x y hq
  constructor
  · simpa using integral_mono (μ:=μ) (integrable_const (q x)) h (fun t => hx (Set.mem_univ t))
  · simpa using integral_mono (μ:=μ) h (integrable_const (q y)) (fun t => hy (Set.mem_univ t))

omit [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [SecondCountableTopology K] [BorelSpace K] [PreconnectedSpace K] [AddCommGroup K] in
theorem indicator_profile {A : Set K} (h : MeasurableSet A) : profile (A.indicator 1) := by
  refine ⟨measurable_one.indicator h,fun x => ?_⟩
  by_cases hx : x ∈ A <;> simp [Set.indicator, hx]

/-- There is a shift for which the two membership tests are independent. -/
theorem mean_overlap {A B : Set K} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∃ t : K, μ.real (A ∩ (fun x => x+t) ⁻¹' B) = μ.real A * μ.real B := by
  obtain ⟨t,ht⟩ := hits_average (μ:=μ) (corr_continuous (μ:=μ) (indicator_profile hA) (indicator_profile hB))
  rw [corr_mean (indicator_profile hA) (indicator_profile hB),
    integral_indicator_one hA, integral_indicator_one hB] at ht
  refine ⟨t, ?_⟩
  rw [← ht, ← integral_indicator_one (hA.inter (hB.preimage (measurePreserving_add_right μ t).measurable)), corr]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ A <;> by_cases h' : x+t ∈ B <;> simp [Set.indicator, h, h']

end
end RealProfiles
end
