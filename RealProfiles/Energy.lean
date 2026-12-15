module

public import RealProfiles.Edges

/-! # The exact loss from a missing interval at the endpoint -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

open MeasureTheory
variable {K : Type} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {D : K → ℝ} {s t v : ℝ}
/-- Special normalisation of the signed correlation law. -/
theorem second_gap (hm : Measurable D) (hd : ∀ x, 0 ≤ D x)
    (H : ∀ v, 0 ≤ v → v < t → 2 * cap μ D 1 v ≤ v * ballMass μ D v)
    (hs : s ∈ Set.Icc 0 t) (hl : ∀ x, s ≤ D x)
    (he : cap μ D 1 t = t^2/4) :
    6 * cap μ D 2 t ≤ t^3 - s^3 := by
  obtain ⟨r,hr,h⟩ : ∃ r ∈ Set.Icc (0:ℝ) 1, r*t = s := by
    rcases (hs.1.trans hs.2).eq_or_lt with h|h
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith [hs.1,hs.2]⟩
    exact ⟨s/t, ⟨div_nonneg hs.1 h.le, (div_le_one h).mpr hs.2⟩,
      div_mul_cancel₀ _ h.ne'⟩
  have hc := cap_gap hm hd H (hs.1.trans hs.2) hr (fun x => h.le.trans (hl x)) (n:=1) le_rfl
  rw [he] at hc
  rw [← h]
  norm_num at hc
  linarith

theorem energy_range {a : K → ℝ} (ha : profile a) : energy μ a ∈ Set.Icc 0 1 :=
  ⟨integral_nonneg (fun _ => sq_nonneg _), (le_abs_self _).trans ha.sq.range⟩

theorem shifted_square {a : K → ℝ} (ha : profile a) (u : ℝ) :
    (∫ x, (a x-u)^2 ∂μ) =
      energy μ a - 2*u*(∫ x, a x ∂μ)+u^2 := by
  simp_rw [show ∀ x, (a x-u)^2 = a x^2 - 2*u*a x + u^2 from fun x => by ring]
  have hi : Integrable (fun x => a x^2-2*u*a x) μ := ha.sq.int.sub (ha.int.const_mul _)
  rw [integral_add hi (integrable_const _),
    integral_sub ha.sq.int (ha.int.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  rfl

end
end RealProfiles
end
