module

public import RealProfiles.Horizontal

/-! # Local control of the second primitive -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {D : K → ℝ} {s t v : ℝ}
theorem second_prefix (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < 1 → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    (hs : s ∈ Set.Icc 0 1) :
    4 * cap μ D 3 1 + 3*s^4 * cap μ D 2 1 ≤
      3*cap μ D 2 1 + 3*s*cap μ D 2 s := by
  have hb := cap_gap (μ:=μ) hm hd (t:=s) (fun u hu hv => H u hu (hv.trans_le hs.2))
    hs.1 (s:=0) ⟨le_rfl,zero_le_one⟩ (fun x => by simpa using hd x) (n:=2) (by decide)
  have hi : IntervalIntegrable (cap μ D 2) volume s 1 := (cap_mono hm hd 2).intervalIntegrable
  have hj : IntervalIntegrable (fun u : ℝ => u^3 * cap μ D 2 1) volume s 1 :=
    (show Continuous (fun u : ℝ => u^3 * cap μ D 2 1) by fun_prop).intervalIntegrable _ _
  have hu := intervalIntegral.integral_mono_on hs.2 hi hj (fun x hx => by
    simpa using cap_scale hm hd H (s:=x) ⟨hs.1.trans hx.1,hx.2⟩
      (v:=1) ⟨zero_le_one,le_rfl⟩ (n:=2) (by decide))
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (a:=0) (cap_mono hm hd 2).intervalIntegrable hi
  rw [cap_integral hm hd (by decide : (2:ℕ) ≠ 0) hs.1,
    cap_integral hm hd (by decide : (2:ℕ) ≠ 0) zero_le_one] at ha
  rw [intervalIntegral.integral_mul_const, integral_pow] at hu
  norm_num at hb hu ha
  linarith

theorem cap_step (hm : Measurable D) (hd : ∀ x, 0 ≤ D x) (s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    cap μ D 2 s + 2*h*cap μ D 1 s + h^2*ballMass μ D s ≤ cap μ D 2 (s+h) := by
  have hA : MeasurableSet {x | D x ≤ s} := measurableSet_le hm measurable_const
  have hB : Integrable ({x | D x ≤ s}.indicator (1 : K → ℝ)) μ :=
    (integrable_const (μ:=μ) (1:ℝ)).indicator hA
  have hC : Integrable (fun x => max (s-D x) 0 ^ 2 + 2*h * max (s-D x) 0 ^ 1) μ :=
    (cap_int hm hd s 2).add ((cap_int hm hd s 1).const_mul _)
  have hD : Integrable (fun x => max (s-D x) 0 ^ 2 + 2*h * max (s-D x) 0 ^ 1 +
      h^2 * {x | D x ≤ s}.indicator (1 : K → ℝ) x) μ := hC.add (hB.const_mul _)
  unfold ballMass cap
  rw [← integral_indicator_one hA, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (cap_int hm hd s 2) ((cap_int hm hd s 1).const_mul _),
    ← integral_add hC (hB.const_mul _)]
  apply integral_mono hD (cap_int hm hd (s+h) 2)

  intro x
  dsimp only [pow_one]
  by_cases hx : D x ≤ s
  · rw [Set.indicator_of_mem (show x ∈ {x | D x ≤ s} from hx),max_eq_left (by linarith : 0 ≤ s-D x),
      max_eq_left (by linarith : 0 ≤ s+h-D x)]
    simp only [Pi.one_apply]
    linarith
  · rw [Set.indicator_of_notMem (show x ∉ {x | D x ≤ s} from hx),max_eq_right (by linarith : s-D x ≤ 0)]
    simp

end
end RealProfiles
end
