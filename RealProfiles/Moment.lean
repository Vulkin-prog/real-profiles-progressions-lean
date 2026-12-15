module

public import RealProfiles.CapScale

/-! # An explicit improvement for laws that stop short of the upper endpoint -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {D : K → ℝ} {s t v : ℝ}
theorem cap_gap (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < t → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    (ht : 0 ≤ t) (hs : s ∈ Set.Icc 0 1) (hsd : ∀ x, s*t ≤ D x) {n : ℕ} (hn : 1 ≤ n) :
    cap μ D (n+1) t / (n+1:ℝ) ≤
      t * ((1-s^(n+2)) / (n+2:ℝ) * cap μ D n t) := by
  rcases ht.eq_or_lt with h₀|h₀
  · rw [← h₀, cap_empty hd (by omega), zero_div, zero_mul]
  have hq : Monotone (fun u => cap μ D n (u*t)) :=
    (cap_mono hm hd n).comp (monotone_id.mul_const ht)
  have hw : (∫ u in (0:ℝ)..s, cap μ D n (u*t)) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a:=0) (b:=s) (μ:=volume) (E:=ℝ))
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hs.1]
    intro u hu
    exact cap_empty (fun x => (mul_le_mul_of_nonneg_right hu.2 ht).trans (hsd x)) (by omega)
  have he : cap μ D (n+1) t / (n+1:ℝ) = t * ∫ u in (0:ℝ)..1, cap μ D n (u*t) := by
    have he' := cap_rescale (μ:=μ) hm hd (n:=n) (by omega) zero_le_one h₀
    rw [mul_one] at he'
    simpa only [mul_comm t] using he'
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable (a:=0) (b:=s)) (hq.intervalIntegrable (a:=s) (b:=1)),
    hw, zero_add]
  apply mul_le_mul_of_nonneg_left _ ht
  have hu : IntervalIntegrable (fun u : ℝ => u^(n+1)) volume s 1 :=
    (continuous_id.pow _).intervalIntegrable s 1
  have hi := intervalIntegral.integral_mono_on hs.2 hq.intervalIntegrable
    (hu.mul_const (cap μ D n t))
    (fun u h => cap_scale hm hd H ⟨hs.1.trans h.1, h.2⟩ ⟨ht,le_rfl⟩ hn)
  rw [intervalIntegral.integral_mul_const, integral_pow, one_pow] at hi
  push_cast at hi
  convert hi using 3; ring

end
end RealProfiles
end
