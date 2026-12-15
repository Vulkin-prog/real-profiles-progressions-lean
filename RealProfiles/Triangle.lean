module

public import RealProfiles.Correlation

/-! # A translation triangle for three different real observables -/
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
theorem sign_triangle {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    a*b+b*c ≤ 1+a*c := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  have h₁ : 0 ≤ (1-a)*(1-c)*(1+b) := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h₂ : 0 ≤ (1+a)*(1+c)*(1-b) := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

omit [CompactSpace K] in
/-- Three different observables and two successive shifts. -/
theorem corr_triangle {k : K → ℝ} (hf : profile f) (hg : profile g) (hk : profile k)
    (s t : K) : corr μ f g s + corr μ g k t ≤ 1 + corr μ f k (s+t) := by
  have hi := (hf.mul (hg.shift s)).int (m:=μ)
  have hj := ((hg.mul (hk.shift t)).shift s).int (m:=μ)
  have hl := (hf.mul (hk.shift (s+t))).int (m:=μ)
  have H := integral_mono (hi.add hj) ((integrable_const (1:ℝ)).add hl) (fun x => by
    simpa only [Pi.add_apply,add_assoc] using
      sign_triangle (hf.2 x) (hg.2 (x+s)) (hk.2 (x+s+t)))
  simp only [Pi.add_apply] at H
  rw [integral_add hi hj, integral_add (integrable_const _) hl,
    integral_add_right_eq_self (fun x => g x * k (x+t)) s] at H
  simpa only [integral_const,probReal_univ,one_smul,corr] using H

omit [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [SecondCountableTopology K] [BorelSpace K] [AddCommGroup K] in
theorem profile.times (hf : profile f) {a : ℝ} (ha : |a| ≤ 1) :
    profile (fun x => a*f x) :=
  (show profile (fun _ : K => a) from ⟨measurable_const,fun _ => ha⟩).mul hf

theorem choose_spin (a : ℝ) : ∃ e : ℝ, |e| = 1 ∧ e*a = |a| := by
  rcases le_total 0 a with h|h
  · exact ⟨1,by simp,by simp [abs_of_nonneg h]⟩
  exact ⟨-1,by norm_num, by simp [abs_of_nonpos h]⟩

omit [CompactSpace K] in
theorem corr_abs_triangle {k : K → ℝ} (hf : profile f) (hg : profile g) (hk : profile k)
    (s t : K) : |corr μ f g s| + |corr μ g k t| ≤ 1 + |corr μ f k (s+t)| := by
  obtain ⟨a,ha,hA⟩ := choose_spin (corr μ f g s)
  obtain ⟨b,hb,hB⟩ := choose_spin (corr μ g k t)
  have H := corr_triangle (μ:=μ) (hf.times ha.le) hg (hk.times hb.le) s t
  have h₁ (x y : ℝ) : x*(b*y) = b*(x*y) := by ring
  have h₂ (x y : ℝ) : a*x*(b*y) = a*b*(x*y) := by ring
  unfold corr at *
  simp_rw [h₂, h₁, mul_assoc a, integral_const_mul] at H
  rw [hA, hB] at H
  apply H.trans
  gcongr
  exact (le_abs_self _).trans_eq (by simp [abs_mul, ha, hb])

end
end RealProfiles
end
