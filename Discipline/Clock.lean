import Discipline.Core
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Discipline
open Filter Topology

def G (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1 + r * G r n

def W (b : ℝ) (k : ℕ) (d : ℝ) := d * G (d*(1-b)) k

variable {b d r x y : ℝ} {k : ℕ}

theorem G_nonneg (hr : 0 ≤ r) (n : ℕ) : 0 ≤ G r n := by
  induction n with
  | zero => simp [G]
  | succ n ih => rw [G]; positivity

theorem W_next (b d : ℝ) (k : ℕ) :
    W b (k+1) d = d * (1 + (1-b)*W b k d) := by
  unfold W
  rw [G]
  ring

theorem W_nonneg (hb : b ≤ 1) (hd : 0 ≤ d) (n : ℕ) : 0 ≤ W b n d :=
  mul_nonneg hd (G_nonneg (mul_nonneg hd (sub_nonneg.mpr hb)) _)

theorem W_pos (hb : b ≤ 1) (hd : 0 < d) (hk : 0 < k) : 0 < W b k d := by
  cases k with
  | zero => contradiction
  | succ n =>
    rw [W_next]
    exact mul_pos hd (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (sub_nonneg.mpr hb) (W_nonneg hb hd.le _)))

theorem W_id (b d : ℝ) (n : ℕ) :
    (1-d*(1-b))*W b n d = d*(1-(d*(1-b))^n) := by
  induction n with
  | zero => simp [W,G]
  | succ n ih =>
    rw [W_next,pow_succ]
    linear_combination d*(1-b)*ih

theorem W_step (b d : ℝ) (n : ℕ) :
    W b (n+1) d - W b n d = d*(d*(1-b))^n := by
  rw [W_next]
  linarith only [W_id b d n]

theorem W_length (hb : b < 1) (hd : 0 < d) : StrictMono (fun n => W b n d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply sub_pos.mp
  rw [W_step]
  exact mul_pos hd (pow_pos (mul_pos hd (sub_pos.mpr hb)) _)

theorem W_cont (b : ℝ) (n : ℕ) : Continuous (W b n) := by
  induction n with
  | zero => rw [show W b 0 = fun _ => 0 by funext; simp [W,G]]; exact continuous_const
  | succ n ih =>
    rw [show W b (n+1) = fun d => d*(1+(1-b)*W b n d) from funext fun _ => W_next _ _ _]
    exact continuous_id.mul (continuous_const.add (continuous_const.mul ih))

theorem W_strict (hb : b ≤ 1) (hk : 0 < k) : StrictMonoOn (W b k) (Set.Ici 0) := by
  induction k with
  | zero => contradiction
  | succ n ih =>
    intro s hs t ht h
    rw [W_next,W_next]
    have hst : W b n s ≤ W b n t := by
      by_cases hn : 0 < n
      · exact (ih hn hs ht h).le
      · simp [show n = 0 by omega,W,G]
    have hp := sub_nonneg.mpr hb
    exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg h
      (add_le_add_right (mul_le_mul_of_nonneg_left hst hp) _)
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp (W_nonneg hb hs _))) ht

/-- Sharp interior root with both closed inequalities. -/
theorem critical (hb : b ≤ 1) (hk : 0 < k) (hx : 0 < x) (h : x < W b k 1) :
    ∃! t, t ∈ Set.Ioo (0:ℝ) 1 ∧ W b k t = x ∧
      ∀ d : ℝ, 0 ≤ d → ((x ≤ W b k d ↔ t ≤ d) ∧ (W b k d ≤ x ↔ d ≤ t)) := by
  have hz : W b k 0 = 0 := by simp [W]
  obtain ⟨t,⟨ht,hu⟩,he⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (W_cont b k).continuousOn (show x ∈ Set.Icc (W b k 0) (W b k 1) from
      ⟨hz.le.trans hx.le,h.le⟩)
  have hm := W_strict hb hk
  refine ⟨t,⟨⟨lt_of_le_of_ne ht ?_,lt_of_le_of_ne hu ?_⟩,he,?_⟩,?_⟩
  · intro eq; subst t; linarith
  · intro eq; subst t; linarith
  · intro d hd
    rw [← he]
    exact ⟨hm.le_iff_le ht hd,hm.le_iff_le hd ht⟩
  · intro z hz'
    exact hm.injOn hz'.1.1.le ht (hz'.2.1.trans he.symm)

theorem no_root (hb : b ≤ 1) (hk : 0 < k) (hd : 0 ≤ d) (ht : d < 1)
    (hx : W b k 1 ≤ x) : W b k d < x :=
  lt_of_lt_of_le (W_strict hb hk hd (zero_le_one' ℝ) ht) hx

theorem W_limit (hb : 0 ≤ b) (hu : b ≤ 1) (hd : 0 < d) (ht : d < 1) :
    Tendsto (fun n => W b n d) atTop (𝓝 (d/(1-d*(1-b)))) := by
  have hr := mul_nonneg hd.le (sub_nonneg.mpr hu)
  have hq : d*(1-b) < 1 := by nlinarith
  have E : (fun n => W b n d) = (fun n : ℕ => d*(1-(d*(1-b))^n)/(1-d*(1-b))) := by
    funext n
    rw [eq_div_iff (sub_pos.mpr hq).ne',mul_comm]
    exact W_id _ _ _
  rw [E]
  have L := (tendsto_const_nhds (x := d) |>.mul
    (tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hq))).div_const (1-d*(1-b))
  simpa using L

theorem length_frontier (hb : 0 ≤ b) (hu : b < 1) (hd : 0 < d) (ht : d < 1)
    (hx : 0 < x) :
    (∃ n : ℕ, x ≤ W b n d) ↔ x/(1+(1-b)*x) < d := by
  have hp : 0 < 1+(1-b)*x := by nlinarith
  have hq : 0 < 1-d*(1-b) := by nlinarith
  rw [div_lt_iff₀ hp]
  constructor
  · rintro ⟨n,hn⟩
    have hpow := mul_pos hd (pow_pos (mul_pos hd (sub_pos.mpr hu)) n)
    linarith only [W_id b d n,mul_le_mul_of_nonneg_left hn hq.le,hpow]
  · intro h
    have h' : x < d/(1-d*(1-b)) := (lt_div_iff₀ hq).mpr (by linarith)
    obtain ⟨n,hn⟩ := ((W_limit hb hu.le hd ht).eventually (lt_mem_nhds h')).exists
    exact ⟨n,le_of_lt hn⟩

def Window (b x y : ℝ) (n : ℕ) (d : ℝ) := x ≤ W b n d ∧ W b n d ≤ y

theorem adjacent (hu : b < 1) (hk : 0 < k) (hd : 0 < d)
    (he : W b k d = x) (hx : 0 < x) (ht : d < 1) :
    (∃ t ∈ Set.Ioo (0:ℝ) 1, Window b x y k t ∧ Window b x y (k+1) t) ↔
      d ≤ y/(1+(1-b)*x) := by
  have hp : 0 < 1+(1-b)*x := by nlinarith
  rw [le_div_iff₀ hp,← he,← W_next]
  constructor
  · rintro ⟨t,ht',h1,h2⟩
    have hdt := ((W_strict hu.le hk).le_iff_le hd.le ht'.1.le).mp h1.1
    exact ((W_strict hu.le (Nat.succ_pos k)).monotoneOn hd.le ht'.1.le hdt).trans h2.2
  · intro h
    have hle : W b k d ≤ W b (k+1) d := (W_length hu hd (Nat.lt_succ_self k)).le
    exact ⟨d,⟨hd,ht⟩,⟨le_rfl,hle.trans h⟩,hle,h⟩

theorem interpolate (hu : b < 1) (hd : 0 < d) (h : W b k d ≤ x) (h' : x ≤ W b (k+1) d) :
    ∃! p : ℝ, p ∈ Set.Icc (0:ℝ) 1 ∧ (1-p)*W b k d + p*W b (k+1) d = x := by
  have hp : 0 < W b (k+1) d - W b k d := sub_pos.mpr (W_length hu hd (Nat.lt_succ_self k))
  refine ⟨(x-W b k d)/(W b (k+1) d-W b k d),⟨⟨div_nonneg (sub_nonneg.mpr h) hp.le,
    (div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩,?_⟩
  · field_simp; ring
  · intro p h₁
    rw [eq_div_iff hp.ne']
    linarith only [h₁.2]
end Discipline
