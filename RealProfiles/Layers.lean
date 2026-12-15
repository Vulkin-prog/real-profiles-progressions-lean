module

public import RealProfiles.Kneser
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Distribution functions and their first primitives -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {D : K → ℝ} {s t v : ℝ}
/-- Closed sublevel mass. -/
def ballMass {K : Type} [MeasurableSpace K] (μ : Measure K) (D : K → ℝ) (s : ℝ) :=
  μ.real {x | D x ≤ s}

/-- Moment of the distance to the upper edge on the indicated sublevel. -/
def cap {K : Type} [MeasurableSpace K] (μ : Measure K) (D : K → ℝ) (n : ℕ) (s : ℝ) :=
  ∫ x, max (s-D x) 0 ^ n ∂μ

theorem ball_mono : Monotone (ballMass μ D) :=
  fun _ _ h => measureReal_mono (fun _ hx => le_trans hx h)

theorem cap_int (hm : Measurable D) (hd : ∀ x, 0 ≤ D x) (s : ℝ) (n : ℕ) :
    Integrable (fun x => max (s-D x) 0 ^ n) μ := by
  apply Integrable.of_bound (by fun_prop) (max s 0 ^ n)
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_self _ (hd x)) le_rfl) _

theorem cap_mono (hm : Measurable D) (hd : ∀ x, 0 ≤ D x) (n : ℕ) :
    Monotone (cap μ D n) := by
  intro x y h
  exact integral_mono (cap_int hm hd x n) (cap_int hm hd y n)
    (fun _ => pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub h le_rfl) le_rfl) _)

theorem mass_integral (hm : Measurable D) (hd : ∀ x, 0 ≤ D x) (hv : 0 ≤ v) :
    (∫ u in (0:ℝ)..v, ballMass μ D u) = cap μ D 1 v := by
  unfold cap
  simp only [pow_one]
  have hi := cap_int (μ:=μ) hm hd v 1
  simp only [pow_one] at hi
  rw [hi.integral_eq_integral_Ioc_meas_le (.of_forall fun _ => le_max_right _ _)
    (.of_forall fun x => max_le (sub_le_self _ (hd x)) hv)]
  have hr := intervalIntegral.integral_comp_sub_left (a:=0) (b:=v) (ballMass μ D) v
  rw [sub_self, sub_zero] at hr
  rw [← hr, intervalIntegral.integral_of_le hv]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  apply congrArg μ.real
  ext x
  simp only [Set.mem_ofPred_eq, le_max_iff, not_le.mpr hu.1, or_false]
  constructor <;> intro a <;> linarith

end
end RealProfiles
end
