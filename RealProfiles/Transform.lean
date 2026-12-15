module

public import RealProfiles.Split

/-! # A transform preserving total mass and shrinking one summand -/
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

variable {A B S : Set K}

/-- If S covers A+B, the second set can be replaced by a set of mass μ(A)μ(B)
while keeping the combined mass and the cover. -/
theorem transform (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ S) :
    ∃ C D : Set K, MeasurableSet C ∧ MeasurableSet D ∧
      μ.real C + μ.real D = μ.real A + μ.real B ∧ μ.real D = μ.real A * μ.real B ∧
      ∀ x ∈ C, ∀ y ∈ D, x+y ∈ S := by
  obtain ⟨t,ht⟩ := mean_overlap (μ:=μ) hA hB
  let T := (fun x => x+t) ⁻¹' B
  have hm := measurePreserving_add_right μ t
  have hn := measurePreserving_add_right μ (-t)
  have hT : MeasurableSet T := hB.preimage hm.measurable
  have hD : MeasurableSet (A ∩ T) := hA.inter hT
  refine ⟨A ∪ T, (fun x => x+(-t)) ⁻¹' (A ∩ T),
    hA.union hT, hD.preimage hn.measurable, ?_, ?_, ?_⟩
  · rw [hn.measureReal_preimage hD.nullMeasurableSet,
      measureReal_union_add_inter hT, show μ.real T = μ.real B from
        hm.measureReal_preimage hB.nullMeasurableSet]
  · rw [hn.measureReal_preimage hD.nullMeasurableSet]
    exact ht
  · intro x hx y hy
    change y + -t ∈ A ∧ (y + -t)+t ∈ B at hy
    rw [neg_add_cancel_right] at hy
    rcases hx with h₁|h₂
    · exact h x h₁ y hy.2
    · rw [show x+y = (y + -t)+(x+t) by abel]
      exact h _ hy.1 _ h₂

omit [CompactSpace K] [SecondCountableTopology K] [PreconnectedSpace K] in
theorem covered_mass (hS : MeasurableSet S) (hp : 0 < μ.real B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ S) : μ.real A ≤ μ.real S := by
  obtain ⟨y,hy⟩ := Set.ne_empty_iff_nonempty.mp (show B ≠ ∅ from by
    rintro rfl; simp at hp)
  have ht := measurePreserving_add_right μ y
  rw [← ht.measureReal_preimage hS.nullMeasurableSet]
  exact measureReal_mono (fun x hx => h x hx y hy)

end
end RealProfiles
end
