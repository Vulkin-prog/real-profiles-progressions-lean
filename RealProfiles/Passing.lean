module

public import RealProfiles.Obstruction
public import RealProfiles.Main
public import RealProfiles.Cesaro

/-! # A quantitative limit argument with the three dilations -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section


/-- The elementary limit argument, separated from the spectral theorem. -/
theorem passage {a b : ℕ → ℝ} {L e w r : ℝ}
    (hr : r ∈ Set.Icc 0 1) (he : 0 ≤ e)
    (hw : w ≤ 3/4*(1-r)*e)
    (hc : ∀ i, b i ≤ envelope (a i))
    (hd : ∀ i, 1/25000 ≤ envelope (a i)-b i+(a i)^2+(a (2*i))^2+(a (4*i))^2)
    (h₂ : ∀ k : ℕ, 0 < k → Tendsto (av (fun i => (a (k*i))^2)) atTop (𝓝 e))
    (h₃ : Tendsto (av (fun i => |a i|^3)) atTop (𝓝 w))
    (hL : Tendsto (av b) atTop (𝓝 L)) :
    L + 2*r*e ≤ 1/3 ∧ 1/25000 ≤ 1/3-L+3*e ∧ r ≤ 62500*(1/3-L) := by
  have ha : Tendsto (av (fun i => (a i)^2)) atTop (𝓝 e) := by simpa using h₂ 1 one_pos
  have hv : Tendsto (av (fun i => envelope (a i))) atTop (𝓝 (1/3-2*e+8/3*w)) := by
    refine ((tendsto_const_nhds (x:=(1/3:ℝ)) |>.sub (ha.const_mul 2)).add
      (h₃.const_mul (8/3))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    simp only [envelope,av_add,av_sub,av_mul,av_const _ hn]
  have h₁ := le_of_tendsto_of_tendsto hL hv (Eventually.of_forall (av_le hc))
  have h₄ : 1/25000 ≤ (1/3-2*e+8/3*w)-L+e+e+e := by
    apply ge_of_tendsto ((((hv.sub hL).add ha).add (h₂ 2 (by decide))).add (h₂ 4 (by decide)))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    simpa only [av_add,av_sub,av_const _ hn,Pi.add_apply,Pi.sub_apply] using
      av_le (f:=fun _ => 1/25000) hd N
  have h₅ : L + 2*r*e ≤ 1/3 := by linarith
  have h₆ : 1/25000 ≤ 1/3-L+3*e := by linarith [mul_nonneg hr.1 he]
  refine ⟨h₅,h₆,?_⟩
  have h₇ : 0 ≤ 1/3-L := by linarith [mul_nonneg hr.1 he]
  nlinarith [mul_le_mul_of_nonneg_right h₆ hr.1,
    mul_le_mul_of_nonneg_left hr.2 h₇]

end
end RealProfiles
end
