module

public import RealProfiles.Cesaro

/-! # Removing a vanishing variance error, including on subprogressions -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section


theorem av_stride (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {k N : ℕ} (hk : 0 < k) (hn : 0 < N) :
    av (fun n => w (k*n)) N ≤ k*av w (k*N) := by
  rw [av,av,Nat.cast_mul,← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (k:ℝ) ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hi (i : ℕ) : k*(i+1) - 1 + 1 = k*(i+1) := Nat.sub_add_cancel (show 0 < k*(i+1) by positivity)
  apply sum_le_sum_of_injOn (fun i => k*(i+1)-1)
  · intro i _ j _ hij
    have h : k*(i+1) = k*(j+1) := (hi i).symm.trans ((congrArg (·+1) hij).trans (hi j))
    exact Nat.succ.inj (mul_left_cancel₀ hk.ne' h)
  · intro x hx
    obtain ⟨i,h,e⟩ := mem_image.mp hx
    rw [← e,mem_range]
    have := Nat.mul_le_mul_left k (show i+1 ≤ N from mem_range.mp h)
    have : 0 < k*(i+1) := by positivity
    omega
  · intro i _
    rw [hi]
  · exact fun i _ _ => hw _

theorem av_jensen (w : ℕ → ℝ) {N : ℕ} (hn : 0 < N) :
    (av w N)^2 ≤ av (fun n => (w n)^2) N := by
  have h := av_le (f:=fun n => 2*av w N*w n)
    (g:=fun n => (av w N)^2 + (w n)^2) (fun n => by nlinarith [sq_nonneg (av w N-w n)]) N
  rw [av_add,av_const _ hn,av_mul] at h
  linarith

theorem av_perturb {a b w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hz : Tendsto (av w) atTop (𝓝 0)) {k : ℕ} (hk : 0 < k)
    (hd : ∀ n, (a n-b n)^2 ≤ 9*w (k*n)) {x : ℝ} (hb : Tendsto (av b) atTop (𝓝 x)) :
    Tendsto (av a) atTop (𝓝 x) := by
  have hkt : Tendsto (fun n => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  have hu := (((hz.comp hkt).const_mul (k:ℝ)).const_mul 9).sqrt
  rw [mul_zero,mul_zero,Real.sqrt_zero] at hu
  have h : Tendsto (fun n => av a n-av b n) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    rw [Real.dist_eq,sub_zero,← av_sub]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    refine (av_jensen _ hn).trans ((av_le hd N).trans ?_)
    rw [av_mul]
    exact mul_le_mul_of_nonneg_left (av_stride w hw hk hn) (by norm_num)
  simpa only [sub_add_cancel,zero_add] using h.add hb

end
end RealProfiles
end
