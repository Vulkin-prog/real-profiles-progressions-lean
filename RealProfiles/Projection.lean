module

public import RealProfiles.Uniform

/-! # Correlation errors from projecting a stationary observable -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {T : X → X} {A B F : X → ℝ}
/-- Two-point correlation. -/
def lag {X : Type} [MeasurableSpace X] (ν : Measure X) (T : X → X) (A : X → ℝ) :=
  ∫ x, A x*A (T x) ∂ν

/-- Product at consecutive times, without conjugation for real profiles. -/
def stepPair {X : Type} (T : X → X) (F : X → ℝ) := fun x => F x*F (T x)

/-- Integral characterisation of projection to a probability factor. -/
def projects {K X : Type} [MeasurableSpace K] [MeasurableSpace X]
    (ν : Measure X) (μ : Measure K) (ψ : X → K) (A : X → ℝ) (f : K → ℝ) :=
  ∀ g, profile g → (∫ x, A x * g (ψ x) ∂ν) = ∫ y, f y * g y ∂μ

theorem residual_bound (ht : MeasurePreserving T ν ν) (ha : profile A) (hb : profile B)
    (h₀ : (∫ x, A x * B x ∂ν) = energy ν B)
    (h₁ : (∫ x, A x * B (T x) ∂ν) = lag ν T B)
    (h₂ : (∫ x, B x * A (T x) ∂ν) = lag ν T B) :
    |lag ν T A - lag ν T B| ≤ energy ν A-energy ν B := by
  let R := fun x => (A x-B x)^2
  let W := fun x => A x*A (T x)-A x*B (T x)-(B x*A (T x)-B x*B (T x))
  have hr : Integrable R ν := by
    apply Integrable.of_bound (by unfold R;have := ha.1;have := hb.1;fun_prop) 4
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hu := abs_sub_le (A x) 0 (B x)
    rw [sub_zero,zero_sub,abs_neg] at hu
    nlinarith [ha.2 x,hb.2 x,sq_abs (A x-B x),abs_nonneg (A x-B x)]
  have hs := ht.integrable_comp_of_integrable hr
  have hA := ha.comp ht.measurable
  have hB := hb.comp ht.measurable
  have hu : Integrable (fun x => A x*A (T x)-A x*B (T x)) ν :=
    (ha.mul hA).int.sub (ha.mul hB).int
  have hv : Integrable (fun x => B x*A (T x)-B x*B (T x)) ν :=
    (hb.mul hA).int.sub (hb.mul hB).int
  have hw : Integrable W ν := hu.sub hv
  have hh := integral_mono (hw.abs.const_mul 2) (hr.add hs) (fun x => by
    change 2*|W x| ≤ R x+R (T x)
    rw [show W x = (A x-B x)*(A (T x)-B (T x)) by unfold W;ring, abs_mul]
    unfold R
    nlinarith [sq_nonneg (|A x-B x|-|A (T x)-B (T x)|),
      sq_abs (A x-B x),sq_abs (A (T x)-B (T x))])
  have hm : Measurable R := by unfold R; have := ha.1; have := hb.1; fun_prop
  rw [integral_const_mul, integral_add' hr hs] at hh
  change _ ≤ _ + ∫ x, R (T x) ∂ν at hh
  rw [transport ht hm] at hh
  have hR : (∫ x, R x ∂ν) = energy ν A-energy ν B := by
    have H : Integrable (fun x => A x^2-2*(A x*B x)) ν :=
      ha.sq.int.sub ((ha.mul hb).int.const_mul _)
    unfold R
    simp_rw [show ∀ x, (A x-B x)^2 = A x^2-2*(A x*B x)+B x^2 from fun x => by ring]
    rw [integral_add H hb.sq.int, integral_sub ha.sq.int ((ha.mul hb).int.const_mul _),
      integral_const_mul, h₀]
    unfold energy
    ring
  have hW : (∫ x, W x ∂ν) = lag ν T A-lag ν T B := by
    unfold W
    rw [integral_sub hu hv, integral_sub (ha.mul hA).int (ha.mul hB).int,
      integral_sub (hb.mul hA).int (hb.mul hB).int, h₁, h₂]
    unfold lag
    ring
  rw [← hW, ← hR]
  exact abs_integral_le_integral_abs.trans (by linarith)

end
end RealProfiles
end
