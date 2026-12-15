module

public import RealProfiles.Recursion

/-! # The norm lost on projecting to a probability factor -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K X : Type} [MeasurableSpace K] [MeasurableSpace X]
    {μ : Measure K} [IsProbabilityMeasure μ]
    {ν : Measure X} [IsProbabilityMeasure ν] {ψ : X → K}
    {F : X → ℝ} {f : K → ℝ}
theorem sign_ae (hf : profile f) (he : energy μ f = 1) :
    ∀ᵐ y ∂μ, |f y| = 1 := by
  have hm : Integrable (fun y => 1-f y^2) μ := (integrable_const _).sub hf.sq.int
  have hh : (∫ y, 1-f y^2 ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) hf.sq.int,integral_const,probReal_univ,one_smul]
    exact sub_eq_zero.mpr he.symm
  have hn : 0 ≤ (fun y => (1:ℝ)-f y^2) :=
    fun y => sub_nonneg.mpr ((le_abs_self _).trans (hf.sq.2 y))
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hm).mp hh] with y hy
  change 1-f y^2 = 0 at hy
  nlinarith [sq_abs (f y),abs_nonneg (f y)]

omit [IsProbabilityMeasure μ] in
theorem square_error (hp : MeasurePreserving ψ ν μ) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ F f) :
    Integrable (fun x => (F x-f (ψ x))^2) ν ∧
    (∫ x, (F x-f (ψ x))^2 ∂ν) = energy ν F - energy μ f := by
  have hb := hf.comp hp.measurable
  have hu : Integrable (fun x => F x^2-2*(F x*f (ψ x))) ν :=
    ha.sq.int.sub ((ha.mul hb).int.const_mul _)
  simp_rw [show ∀ x, (F x-f (ψ x))^2 = F x^2-2*(F x*f (ψ x))+f (ψ x)^2 from fun x => by ring]
  refine ⟨hu.add hb.sq.int,?_⟩
  rw [integral_add hu hb.sq.int,integral_sub ha.sq.int ((ha.mul hb).int.const_mul _),
    integral_const_mul,h f hf,transport hp hf.sq.1]
  unfold energy
  simp only [← pow_two]
  ring

omit [IsProbabilityMeasure μ] in
theorem distance_bound (hp : MeasurePreserving ψ ν μ) (ha : profile F) (hf : profile f)
    (h : projects ν μ ψ F f) :
    (∫ x, (F x-f (ψ x))^2 ∂ν) ≤ 1-energy μ f := by
  rw [(square_error hp ha hf h).2]
  exact sub_le_sub (energy_range ha).2 le_rfl

end
end RealProfiles
end
