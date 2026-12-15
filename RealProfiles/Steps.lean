module

public import RealProfiles.Projection

/-! # Stationary two-step and four-step comparisons for the derivative -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {T : X → X} {A B F : X → ℝ}
theorem profile.paired (hf : profile F) (ht : Measurable T) : profile (stepPair T F) :=
  hf.mul (hf.comp ht)

theorem lag_two (ht : MeasurePreserving T ν ν) (hf : profile F) :
    |lag ν T (stepPair T F)-lag ν (T ∘ T) F| ≤ 1-energy ν (stepPair T F) := by
  have hG := hf.paired ht.measurable
  have hp := (hG.paired ht.measurable).int (m:=ν)
  have hq := (hf.paired (ht.comp ht).measurable).int (m:=ν)
  unfold lag energy
  erw [← integral_sub hp hq, ← probReal_univ (μ:=ν)]
  have hi : Integrable (fun x => 1-stepPair T F x ^ 2) ν :=
    (integrable_const _).sub hG.sq.int
  refine abs_integral_le_integral_abs.trans ?_
  have he : ∫ x, 1-stepPair T F x ^ 2 ∂ν = ν.real Set.univ - ∫ x, stepPair T F x ^2 ∂ν := by
    rw [integral_sub (integrable_const _) hG.sq.int, integral_const, smul_eq_mul, mul_one]
  rw [← he]
  have hj : Integrable (fun x => stepPair T F x * stepPair T F (T x)-F x*F ((T ∘ T) x)) ν :=
    hp.sub hq
  apply integral_mono hj.abs hi
  intro x
  change |F x * F (T x) * (F (T x)*F (T (T x))) - F x*F (T (T x))| ≤ 1-(F x*F (T x))^2
  rw [show F x * F (T x) * (F (T x)*F (T (T x))) - F x*F (T (T x)) =
      F x * F (T (T x)) * (F (T x)^2-1) by ring, abs_mul]
  have h₀ : F (T x)^2 ≤ 1 := (le_abs_self _).trans (hf.sq.2 _)
  have h₁ : F x^2 ≤ 1 := (le_abs_self _).trans (hf.sq.2 _)
  rw [abs_of_nonpos (sub_nonpos.mpr h₀), mul_pow]
  apply (mul_le_of_le_one_left (by linarith : 0 ≤ -(F (T x)^2-1))
      ((hf.paired (ht.comp ht).measurable).2 x)).trans
  nlinarith [mul_le_of_le_one_left (sq_nonneg (F (T x))) h₁]

theorem lag_four (ht : MeasurePreserving T ν ν) (hf : profile F) :
    -1-2*lag ν (T ∘ T) (stepPair T F) ≤ lag ν ((T ∘ T) ∘ (T ∘ T)) F := by
  let U := T ∘ T
  let G := stepPair T F
  let P := stepPair U G
  have hu := ht.comp ht
  have hg := hf.paired ht.measurable
  have hp : profile P := hg.paired hu.measurable
  have hq := hf.paired (hu.comp hu).measurable
  have hi : Integrable (fun x => P x + P (T x)) ν := hp.int.add (hp.comp ht.measurable).int
  have H := integral_mono (μ:=ν) ((integrable_const (-1:ℝ)).sub hi) hq.int (fun x => by
    have hb : |F (T x)*(F (T (T x))*F (T (T (T x))))| ≤ 1 :=
      (hf.mul (hg.comp ht.measurable)).2 (T x)
    have H := sign_triangle (hf.2 x) ((abs_neg _).le.trans hb) (hf.2 (T (T (T (T x)))))
    simp only [P, G, U, Function.comp_apply, Pi.sub_apply, stepPair]
    linarith)
  simp only [Pi.sub_apply] at H
  rw [integral_sub (integrable_const _) hi, integral_add hp.int (hp.comp ht.measurable).int,
    transport ht hp.1, integral_const, probReal_univ, one_smul, ← two_mul] at H
  exact H

end
end RealProfiles
end
