module

public import RealProfiles.TransferMatrix
public import RealProfiles.Parameters

/-! # Balanced and pure fifth-torsion shifts -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RealProfiles
@[expose] public section

variable {r m : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ}
theorem balanced_type (k : ℕ) :
    shiftType k k = fun y => prodShift y ^ k := by
  funext y
  rw [shiftType,prodShift,mul_pow]
  ring

theorem adjacent_type (k : ℕ) :
    shiftType (k+1) k = fun y => midShift y * prodShift y ^ k := by
  funext y
  rw [shiftType,prodShift,midShift,mul_pow,pow_succ,pow_succ]
  ring

theorem endpoint_odd (hm : Odd m) :
    endpoint m (shiftType m 0) = 0 := by
  have hp := hm.pos
  unfold endpoint shiftType
  simp only [add_zero,zero_pow hp.ne',pow_zero,mul_one,one_mul,add_neg_cancel,
    zero_div,add_zero,zero_add,hm.neg_one_pow]
  rw [div_pow,one_pow]
  field_simp
  ring

theorem endpoint_pos (hr : r ≤ m+1) (hm : Odd m) {i j : ℕ}
    (hn : 0 < i+j) (hd : i+j ≤ r) :
    0 ≤ endpoint m (shiftType i j) := by
  have ht (n : ℕ) (h : 0 < n) (hu : n ≤ r) : 0 ≤ endpoint m (shiftType n 0) := by
    unfold endpoint shiftType
    apply div_nonneg _ (by positivity)
    simp only [add_zero,zero_pow h.ne',pow_zero,mul_one,one_mul,add_neg_cancel,
      zero_div,add_zero,zero_add]
    rcases Nat.even_or_odd n with he|ho
    · rw [he.neg_one_pow];positivity
    rw [ho.neg_one_pow,div_pow,one_pow]
    have hh : n ≤ m := by
      have he : Even (m+1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hm)
      by_contra! hh
      exact (Nat.not_even_iff_odd.mpr ho) (by rwa [show n=m+1 by omega])
    have hw : (2:ℝ)^n ≤ 2^m := pow_le_pow_right₀ (by norm_num) hh
    field_simp
    linarith
  rcases j.eq_zero_or_pos with h|h
  · subst j;exact ht i (by omega) (by omega)
  rcases i.eq_zero_or_pos with h'|h'
  · subst i
    rw [show shiftType 0 j=shiftType j 0 by funext y;unfold shiftType;ring]
    exact ht j h (by omega)
  simp [endpoint,shiftType,zero_pow h.ne',zero_pow h'.ne']

end
end RealProfiles
end
