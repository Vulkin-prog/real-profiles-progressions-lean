module

public import RealProfiles.Absolute

/-! # Cubic averages and derivative energies as measurable functions of the step -/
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
/-- Eighth power of U³ in the compact abelian model. -/
def U3 {K : Type} [AddCommGroup K] [MeasurableSpace K] (μ : Measure K) (f : K → ℝ) :=
  ∫ t, U2 μ (fold t f) ∂μ

theorem cube_profile (hf : profile f) : profile (fun t => U2 μ (fold t f)) := by
  constructor
  · have hm : Measurable (fun z : (K × K) × K =>
        f z.2 * f (z.2+z.1.1) * (f (z.2+z.1.2)*f (z.2+z.1.2+z.1.1))) := by
      have := hf.1
      fun_prop
    have hu : Measurable (fun z : K × K => corr μ (fold z.1 f) (fold z.1 f) z.2 ^2) :=
      (hm.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable.pow_const _
    exact (hu.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  · intro t
    exact ((corr_profile (μ:=μ) (hf.folded t)).sq).range

omit [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [BorelSpace K] [CompactSpace K] [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] in
theorem fold_energy (f : K → ℝ) (t : K) :
    energy μ (fold t f) = corr μ (fun x => f x^2) (fun x => f x^2) t := by
  simp only [energy, fold, corr, mul_pow]

theorem derivative_profile (hf : profile f) : profile (energy μ ∘ (fun t => fold t f)) := by
  simp only [Function.comp_def, fold_energy]
  exact corr_profile hf.sq

omit [CompactSpace K] in
theorem derivative_mean (hf : profile f) :
    (∫ t, energy μ (fold t f) ∂μ) = (energy μ f)^2 := by
  simp_rw [fold_energy]
  rw [corr_mean hf.sq hf.sq, pow_two]
  rfl

end
end RealProfiles
end
