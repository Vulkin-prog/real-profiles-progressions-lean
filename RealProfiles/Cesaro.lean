module

public import RealProfiles.Uniform

/-! # Averages from the first through the Nth shift -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section


/-- Cesàro average of the first N positive shifts. -/
def av (f : ℕ → ℝ) (N : ℕ) := (∑ i ∈ range N, f (i+1)) / N

theorem av_add (f g : ℕ → ℝ) (N : ℕ) : av (fun n => f n + g n) N = av f N + av g N := by
  rw [av,av,av,sum_add_distrib,add_div]

theorem av_sub (f g : ℕ → ℝ) (N : ℕ) : av (fun n => f n - g n) N = av f N - av g N := by
  rw [av,av,av,sum_sub_distrib,sub_div]

theorem av_mul (f : ℕ → ℝ) (a : ℝ) (N : ℕ) : av (fun n => a*f n) N = a*av f N := by
  rw [av,av,← mul_sum,mul_div_assoc]

theorem av_const (c : ℝ) {N : ℕ} (hn : 0 < N) : av (fun _ => c) N = c := by
  rw [av,sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem av_le {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) (N : ℕ) : av f N ≤ av g N :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h (i+1)) (Nat.cast_nonneg _)

theorem av_abs {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ n, |f n| ≤ c) (N : ℕ) :
    |av f N| ≤ c := by
  rcases N.eq_zero_or_pos with h₀|hn
  · simpa [av,h₀]
  rw [av,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  apply (abs_sum_le_sum_abs ..).trans
  simpa [mul_comm] using sum_le_sum (s:=range N) (fun i _ => h (i+1))

theorem av_displace {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (j N : ℕ) :
    |av (fun i => f (j+i)) N - av f N| ≤ 2*j/N := by
  have hh (n k : ℕ) : |∑ i ∈ range k, f (n+i+1)| ≤ k := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum (s:=range k) (fun i _ => hf (n+i+1))
  have he := sum_range_add (fun i => f (i+1)) j N
  have hd := sum_range_add (fun i => f (i+1)) N j
  rw [Nat.add_comm] at hd
  rw [av,av, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp_rw [← Nat.add_assoc]
  have hx := hh 0 j
  simp only [Nat.zero_add] at hx
  rw [abs_le] at hx
  have hy := abs_le.mp (hh N j)
  rw [abs_le]
  constructor <;> linarith

end
end RealProfiles
end
