module

public import RealProfiles.Haar
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Correlation is continuous, and its mean factors -/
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
/-- Haar correlation with additive shift. -/
def corr {K : Type} [MeasurableSpace K] [AddCommGroup K]
    (μ : Measure K) (f g : K → ℝ) (t : K) :=
  ∫ x, f x * g (x+t) ∂μ

omit [CompactSpace K] in
theorem corr_mean (hf : profile f) (hg : profile g) :
    (∫ t, corr μ f g t ∂μ) = (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  unfold corr
  rw [integral_integral_swap]
  · simp_rw [integral_const_mul, integral_add_left_eq_self, integral_mul_const]
  exact ((hf.comp measurable_snd).mul (hg.comp (measurable_snd.add measurable_fst))).int

omit [CompactSpace K] [μ.IsAddHaarMeasure] in
theorem corr_unit (hf : profile f) (hg : profile g) (t : K) : |corr μ f g t| ≤ 1 :=
  (hf.mul (hg.shift t)).range

omit [SecondCountableTopology K] in
theorem corr_continuous (hf : profile f) (hg : profile g) :
    Continuous (corr μ f g) := by
  have h₁ : MemLp f 2 μ :=
    MemLp.of_bound hf.1.aestronglyMeasurable 1 (.of_forall fun x => by simpa using hf.2 x)
  have h₂ : MemLp g 2 μ :=
    MemLp.of_bound hg.1.aestronglyMeasurable 1 (.of_forall fun x => by simpa using hg.2 x)
  let F := h₁.toLp f
  let G := h₂.toLp g
  let trans : C(K × K, K) := ⟨fun z => z.2+z.1, continuous_snd.add continuous_fst⟩
  let q : K → Lp ℝ 2 μ := fun t =>
    Lp.compMeasurePreserving _ (measurePreserving_add_right μ t) G
  have hq : Continuous q :=
    (continuous_const (y:=G)).compMeasurePreservingLp trans.curry.continuous
      (fun t => measurePreserving_add_right μ t) (by norm_num)
  have h : Continuous (fun t => inner ℝ (q t) F) := hq.inner continuous_const
  apply h.congr
  intro t
  rw [L2.inner_def, corr]
  apply integral_congr_ae
  have hp := measurePreserving_add_right μ t
  filter_upwards [h₁.coeFn_toLp, Lp.coeFn_compMeasurePreserving G hp,
    hp.quasiMeasurePreserving.ae h₂.coeFn_toLp] with x hA hB hC
  change inner ℝ (q t x) (F x) = _
  rw [hB, Function.comp_apply, hA, hC, RCLike.inner_apply]
  simp

end
end RealProfiles
end
