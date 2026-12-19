import Discipline.Applications
noncomputable section
namespace Discipline

theorem flip_cap {B g f w : ℝ} (hB : 0 < B) (hg : 0 < g) (hw : 0 < w) :
    g ≤ (((1-f)-f)*B-f*g)*w ↔ f ≤ (B*w-g)/((2*B+g)*w) := by
  rw [le_div_iff₀ (by positivity : 0 < (2*B+g)*w)]
  constructor <;> intro h <;> linarith

def feasible (y : ℝ) (k : ℕ) (d : ℝ) :=
  ((exampleGame (9/82) (1/4)).game k).Perfect d ∧
  ((exampleGame (1/10) (y/(10-2*y))).game k).Perfect d

/-- A prescribed first overlap for actual two-player machines. -/
theorem design (N : ℕ) (hn : 0 < N) :
    ∃ y : ℝ, 9/10 < y ∧ y ≤ 603/400 ∧
      (∀ k : ℕ, 0 < k →
        ((∃ d ∈ Set.Ioo (0:ℝ) 1, feasible y k d ∧ feasible y (k+1) d) ↔ N ≤ k)) ∧
      ∀ d ∈ Set.Ioo (0:ℝ) 1, (∃ k : ℕ, 0 < k ∧ feasible y k d) ↔
        (∃ k : ℕ, 0 < k ∧ k < N ∧ Window (1/4) (9/10) y k d) ∨
        (36/67 < d ∧ W (1/4) N d ≤ y) := by
  have hb : (1:ℝ)/4 < 1 := by norm_num
  have hx : (0:ℝ) < 9/10 := by norm_num
  have cap (j : ℕ) (hj : 0 < j) : 9/10 < W (1/4) j 1 :=
    lt_of_lt_of_le (by norm_num [W,G] : 9/10 < W (1/4) 1 1)
      ((W_length hb one_pos).monotone hj)
  obtain ⟨t,⟨ht,he,_⟩,_⟩ := critical hb.le hn hx (cap N hn)
  let y := t*Scale (1/4) (9/10)
  have hy : 9/10 < y := (calibrate hb hx ht.1 he).1
  have htle : t ≤ 9/10 := by
    have H := (W_length hb ht.1).monotone (show 1 ≤ N from hn)
    simp [W,G] at H
    unfold W at he
    linarith
  have hu : y ≤ 603/400 := by unfold y Scale; linarith
  have hm (k : ℕ) (hk : 0 < k) (d : ℝ) (hd : d ∈ Set.Ioo (0:ℝ) 1) :
      feasible y k d ↔ Window (1/4) (9/10) y k d := implementation hu hd.1 hd.2 hk
  refine ⟨y,hy,hu,?_,?_⟩
  · intro k hk
    obtain ⟨s,⟨hs,hf,_⟩,_⟩ := critical hb.le hk hx (cap k hk)
    have hh := adjacent (y := y) hb hk hs.1 hf hx hs.2
    have hy' : y / Scale (1/4) (9/10) = t := mul_div_cancel_right₀ _ (scale_pos hb hx).ne'
    change _ ↔ s ≤ y / Scale (1/4) (9/10) at hh
    rw [hy',← (W_strict hb.le hk).le_iff_le hs.1.le ht.1.le,hf,← he] at hh
    rw [show (W (1/4) N t ≤ W (1/4) k t) ↔ N ≤ k from (W_length hb ht.1).le_iff_le] at hh
    rw [← hh,he]
    exact exists_congr fun d => and_congr_right fun hd =>
      and_congr (hm k hk d hd) (hm _ (Nat.succ_pos k) d hd)
  · intro d hd
    have H := decomposition (m := 1) (y := y) (by norm_num : (0:ℝ) ≤ 1/4) hb hx
      (by decide) hn (by intro j hj; have : j = 0 := (by omega); subst j; norm_num [W,G])
      ht.1 he (by unfold y; rw [mul_div_cancel_right₀ _ (scale_pos hb hx).ne']) hd.1 hd.2
    rw [show (9/10)/Scale (1/4) (9/10) = 36/67 by norm_num [Scale]] at H
    exact (exists_congr fun k => and_congr_right fun hk => hm k hk d hd).trans H
end Discipline
