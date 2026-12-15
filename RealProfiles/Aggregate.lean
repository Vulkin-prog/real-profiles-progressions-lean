module

public import RealProfiles.Cubes

/-! # Averaging the derivative inequality with a tangent at the mean energy -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {D : K → ℝ} {s t v : ℝ}
theorem cube_tangent {u a : ℝ} (hu : u ≤ 1) (ha : a ≤ 1) :
    (1-a)^3-3*(1-a)^2*(u-a) ≤ (1-u)^3 := by
  have h : 0 ≤ (u-a)^2 * (3-2*a-u) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

theorem aggregate {V R B : K → ℝ} (hv : profile V) (hr : profile R) (hb : profile B)
    (h : ∀ t, V t + (1-B t)^3/6 ≤ envelope (R t)) :
    (∫ t, V t ∂μ) + (1-∫ t, B t ∂μ)^3/6 ≤
      1/3 - 2*energy μ R + 8/3*∫ t, |R t|^3 ∂μ := by
  let a := ∫ t, B t ∂μ
  have ht : Integrable (fun t => |R t|^3) μ := by
    simpa only [pow_succ _ 2] using (hr.absval.sq.mul hr.absval).int (m:=μ)
  have hB : Integrable (fun t => B t-a) μ := hb.int.sub (integrable_const _)
  have hQ : Integrable (fun t => V t + (1-a)^3/6) μ := hv.int.add (integrable_const _)
  have hR : Integrable (fun t => 1/3 - 2*R t^2) μ :=
    (integrable_const _).sub (hr.sq.int.const_mul _)
  have hL : Integrable (fun t => V t + (1-a)^3/6 - ((1-a)^2/2)*(B t-a)) μ :=
    hQ.sub (hB.const_mul _)
  have hU : Integrable (fun t => 1/3 - 2*R t^2 + 8/3*|R t|^3) μ :=
    hR.add (ht.const_mul _)
  have he := integral_mono hL hU (fun t => by
    have hh := h t
    unfold envelope at hh
    have hm : a ≤ 1 := (le_abs_self _).trans hb.range
    linarith [cube_tangent ((le_abs_self _).trans (hb.2 t)) hm])
  rw [integral_sub hQ (hB.const_mul _), integral_add hv.int (integrable_const _),
    integral_add hR (ht.const_mul _), integral_sub (integrable_const _) (hr.sq.int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub hb.int (integrable_const _)] at he
  simpa only [a, integral_const, probReal_univ, one_smul, sub_self, mul_zero, sub_zero,
    energy] using he

end
end RealProfiles
end
