module

public import RealProfiles.Half

/-! # A uniform and sharpened version of the doubling lemma -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {T : X → X} {A B F : X → ℝ}
omit [IsProbabilityMeasure ν] in
theorem semi_covers {φ : X → ℝ} {θ : ℝ} (ht : MeasurePreserving T ν ν)
    (h : ∀ᵐ x ∂ν, ∃ k : ℤ, φ (T x) = φ x+θ+k) :
    ∃ u, |u| = 1 ∧ covers ν T (semi ∘ φ) u := by
  obtain ⟨u,hu,hs⟩ := half_edges θ
  refine ⟨u,hu,?_⟩
  unfold covers
  filter_upwards [h,ht.quasiMeasurePreserving.ae h] with x h₀ h₁
  obtain ⟨k,hk⟩ := h₀
  obtain ⟨j,hj⟩ := h₁
  simp only [Function.comp_apply, hj, hk, semi_period,
    show φ x+θ+k+θ = φ x+θ+θ+k by ring]
  exact hs _

theorem sign_difference {s a : ℝ} (hs : |s| = 1) (ha : |a| ≤ 1) :
    |a-s| = 1-s*a := by
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h] at hs
    rw [hs, abs_of_nonpos (by linarith [(abs_le.mp ha).2])]
    ring
  · rw [abs_of_nonpos h] at hs
    rw [abs_of_nonneg (by linarith [(abs_le.mp ha).1])]
    rw [show s = -1 by linarith]
    ring

/-- Lemma 2.4 with the same constant eight for all bounded real observables.
The last correlation can be used with its sign. -/
theorem eight_bound {φ : X → ℝ} {θ : ℝ} (ht : MeasurePreserving T ν ν)
    (hf : profile F) (hm : Measurable φ)
    (h : ∀ᵐ x ∂ν, ∃ k : ℤ, φ (T x) = φ x+θ+k) :
    1-4*|lag ν (T ∘ T) F|-lag ν ((T ∘ T) ∘ T ∘ T) F ≤
      8*∫ x, |F x*F (T x)-semi (φ x)| ∂ν := by
  obtain ⟨u,hu,ho⟩ := semi_covers ht h
  have hs : profile (semi ∘ φ) :=
    ⟨(measurable_of_countable (fun n : ℤ => (-1:ℝ)^n)).comp
      (measurable_const.mul hm).floor, fun x => (semi_unit _).le⟩
  have hh := eight_steps ht hf hs hu.le ho
  have he (x : X) : |F x*F (T x)-semi (φ x)| = 1-semi (φ x)*(F x*F (T x)) :=
    sign_difference (semi_unit _) ((hf.paired ht.measurable).2 x)
  simp_rw [he]
  have hl := le_abs_self (u*lag ν (T ∘ T) F)
  rw [abs_mul,hu,one_mul] at hl
  exact le_trans (by linarith) hh

end
end RealProfiles
end
