module

public import RealProfiles.DoubleMean

/-! # An explicit uniform doubling estimate without an inverse rearrangement theorem -/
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

variable [DivisibleBy K ℤ]

/-- Pointwise control at every step. -/
theorem uniform_doubling (hf : profile f) (ha : |∫ x, f x ∂μ| ≤ 1/2) (t : K) :
    doubling μ f t ^ 3 ≤ 576*loss μ f + 96*(∫ x, f x ∂μ)^2 := by
  let s := doubling μ f t / 4
  have hs : 0 ≤ s := div_nonneg (doubling_nonneg hf t) (by norm_num)
  have hl : s ≤ 1/2 := by
    unfold s doubling
    linarith [(abs_le.mp (corr_unit (μ:=μ) hf hf (t+t))).2, abs_nonneg (corr μ f f t)]
  have h := prefix_law (μ:=μ) hf hs (by linarith)
  have hi := (doubling_cost (μ:=μ) hf t (s:=s) (by unfold s; linarith)).trans
    (doubling_mean_bound hf ha)
  have hn : 0 ≤ loss μ f := sub_nonneg.mpr (mean_U2 hf)
  have hk : 0 ≤ 3*(∫ x, f x ∂μ)^2 + 6*loss μ f := by positivity
  have hx : s^3 ≤ 6*loss μ f+(1/2)*(3*(∫ x, f x ∂μ)^2+6*loss μ f) := by
    linarith [mul_le_mul_of_nonneg_left hi hs,mul_le_mul_of_nonneg_right hl hk]
  unfold s at hx
  linarith

/-- A step, its double and its quadruple cannot all have small correlations
if the projected derivative is close to extremal. The two premises on the
longer steps allow projection error and losses from intermediate squares. -/
theorem derivative_gap (hf : profile f) (t : K) {m₂ m₄ : ℝ}
    (h₂ : |corr μ f f t| ≤ |m₂| + (1-energy μ f))
    (h₄ : -1-2*corr μ f f (t+t) - 2*(1-energy μ f) ≤ m₄) :
    1/25000 ≤ loss μ f + (∫ x, f x ∂μ)^2 + m₂^2 + m₄^2 := by
  by_contra! hc
  have hn : 0 ≤ loss μ f := sub_nonneg.mpr (mean_U2 hf)
  have hm := sq_nonneg (∫ x, f x ∂μ)
  have hp := sq_nonneg m₂
  have hq := sq_nonneg m₄
  have ha : |∫ x, f x ∂μ| ≤ 1/2 := by
    nlinarith [sq_abs (∫ x, f x ∂μ), abs_nonneg (∫ x, f x ∂μ)]
  have hb : |m₂| ≤ 1/150 := by nlinarith [sq_abs m₂, abs_nonneg m₂]
  have hk : m₄ ≤ 1/150 := by nlinarith
  have he : 1-energy μ f ≤ 1/16 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num)
    have hx := sharp_U2 (μ:=μ) hf
    unfold loss at hc
    linarith
  have hi : doubling μ f t ≤ 2/7 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num)
    linarith [uniform_doubling hf ha t]
  unfold doubling at hi
  linarith

end
end RealProfiles
end
