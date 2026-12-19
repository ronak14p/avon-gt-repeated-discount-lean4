import Discipline.Spectrum
import Discipline.Copy
noncomputable section
namespace Discipline

variable {k : ℕ} {d x y b : ℝ}

theorem entry (hb : 0 ≤ b) (hu : b < 1) (hx : 0 < x) :
    (∃ k : ℕ, x < W b k 1) ↔ b*x < 1 := by
  have hp := scale_pos hu hx
  constructor
  · rintro ⟨k,h⟩
    have p := pow_nonneg (sub_nonneg.mpr hu.le) k
    by_cases h0 : b = 0
    · simp [h0]
    have e := W_id b 1 k
    simp only [one_mul] at e
    linarith only [p,e,mul_lt_mul_of_pos_left h (lt_of_le_of_ne hb (Ne.symm h0))]
  · intro h
    have hl : x/Scale b x < 1 := (div_lt_iff₀ hp).mpr (by unfold Scale; linarith)
    obtain ⟨t,ht,ht'⟩ := exists_between hl
    have ht0 := (div_pos hx hp).trans ht
    obtain ⟨k,hk⟩ := (length_frontier hb hu ht0 ht' hx).mpr ht
    have hkp : 0 < k := by
      by_contra! h'
      simp [Nat.eq_zero_of_le_zero h',W,G] at hk
      linarith
    exact ⟨k,hk.trans_lt (W_strict hu.le hkp ht0.le (zero_le_one' ℝ) ht')⟩

theorem fixed_clock_cap (k : ℕ) : W 0 k 1 = (k : ℝ) := by
  induction k with
  | zero => simp [W,G]
  | succ k ih => rw [W_next,ih]; push_cast; ring

theorem Data.noisy_grim (D : Data) (hd : 0 < d) (ht : d < 1) (hB : 0 < D.B)
    (hg : 0 < D.g) (hh : 0 ≤ D.h) (hb : D.b.val = 1) (he : D.e.val = 1)
    (ha : D.a.val < D.q.val) :
    (D.game 1).Perfect d ↔ D.g/((D.q.val-D.a.val)*D.B+(1-D.a.val)*D.g) ≤ d := by
  have hp := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ha) hB)
    (mul_nonneg (sub_nonneg.mpr D.a.property.2) hg.le)
  rw [D.reset_iff hd ht (by decide) hB (by rw [hb,he]),div_le_iff₀ hp]
  simp [Data.lowerCoeff,Data.upperCoeff,hb,he,W,G]
  constructor
  · rintro ⟨H,_⟩; linarith
  · intro H
    refine ⟨by linarith,?_⟩
    nlinarith [mul_nonneg (mul_nonneg D.a.property.1 hh) hd.le]

theorem Data.degradation (D : Data) (hB : 0 < D.B) (hg : 0 < D.g)
    (hn : D.q.val-D.a.val < 1) :
    (D.q.val-D.a.val)*D.B-D.a.val*D.g < D.B ∧
    (D.q.val-D.a.val)*D.B+(1-D.a.val)*D.g < D.B+D.g := by
  constructor <;> linarith only [mul_lt_mul_of_pos_right hn hB,mul_nonneg D.a.property.1 hg.le]

theorem aggregate {ι : Type} (D : ι → Data) (hd : 0 < d) (ht : d < 1) (hk : 0 < k)
    (hB : ∀ i, 0 < (D i).B) (he : ∀ i, (D i).e.val ≤ (D i).b.val)
    (hl : ∀ i, 0 < (D i).lowerCoeff) (hu : ∀ i, 0 < (D i).upperCoeff)
    (hb : ∀ i, (D i).b.val = b)
    (hx : IsGreatest (Set.range fun i => (D i).g/(D i).lowerCoeff) x)
    (hy : IsLeast (Set.range fun i => (D i).h/(D i).upperCoeff) y) :
    (∀ i, ((D i).game k).Perfect d) ↔ Window b x y k d := by
  have H (i : ι) := (D i).window_iff hd ht hk (hB i) (he i) (hl i) (hu i)
  simp_rw [H,hb]
  obtain ⟨i,hi⟩ := hx.1
  obtain ⟨j,hj⟩ := hy.1
  constructor
  · intro h
    exact ⟨hi.ge.trans (h i).1,(h j).2.trans hj.le⟩
  · intro h i
    exact ⟨(hx.2 (Set.mem_range_self i)).trans h.1,h.2.trans (hy.2 (Set.mem_range_self i))⟩

def exampleGame (g h : ℝ) : Data where
  R := 1
  B := 1
  g := g
  h := h
  a := ⟨1/20,by constructor <;> norm_num⟩
  q := ⟨3/20,by constructor <;> norm_num⟩
  b := ⟨1/4,by constructor <;> norm_num⟩
  e := ⟨3/20,by constructor <;> norm_num⟩

theorem implementation (hu : y ≤ 603/400)
    (hd : 0 < d) (ht : d < 1) (hk : 0 < k) :
    (((exampleGame (9/82) (1/4)).game k).Perfect d ∧
     ((exampleGame (1/10) (y/(10-2*y))).game k).Perfect d) ↔
      Window (1/4) (9/10) y k d := by
  rw [Data.reset_iff _ hd ht hk (by norm_num [exampleGame]) (by norm_num [exampleGame]),
      Data.reset_iff _ hd ht hk (by norm_num [exampleGame]) (by norm_num [exampleGame])]
  unfold Window
  norm_num [Data.lowerCoeff,Data.upperCoeff,exampleGame]
  have hp : 0 < 10-2*y := by linarith
  have E : (1/10 + 1/5*(y/(10-2*y)))*(10-2*y) = 1 := by rw [add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']; ring
  generalize W (1/4) k d = w
  have H (w : ℝ) : (1/10 + 1/5*(y/(10-2*y)))*w ≤ y/(10-2*y) ↔ w ≤ y := by
    rw [le_div_iff₀ hp,mul_right_comm,E,one_mul]
  simp only [H]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩; constructor <;> linarith
  · rintro ⟨h₁,h₂⟩; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

open Filter Topology
theorem accumulation (hb : 0 ≤ b) (hu : b < 1) (hx : 0 < x) (hm : ℕ)
    (t : ℕ → ℝ) (hr : ∀ j ≥ hm, 0 < t j ∧ t j < 1 ∧ W b j (t j) = x) :
    Tendsto t atTop (𝓝 (x/Scale b x)) := by
  have hp := div_pos hx (scale_pos hu hx)
  rw [tendsto_order]
  constructor
  · intro z hz
    filter_upwards [eventually_ge_atTop hm] with j hj
    obtain ⟨hd,ht,he⟩ := hr j hj
    exact hz.trans ((length_frontier hb hu hd ht hx).mp ⟨j,he.ge⟩)
  · intro z hz
    have hh := hr hm le_rfl
    have hf : x/Scale b x < 1 :=
      ((length_frontier hb hu hh.1 hh.2.1 hx).mp ⟨hm,hh.2.2.ge⟩).trans hh.2.1
    obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hz hf)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs'
    have h0 := hp.trans hs
    obtain ⟨n,hn⟩ := (length_frontier hb hu h0 h₂ hx).mpr hs
    filter_upwards [eventually_ge_atTop hm,eventually_ge_atTop n,eventually_ge_atTop 1]
      with j hj hj' hj''
    obtain ⟨ht,_,he⟩ := hr j hj
    exact lt_of_le_of_lt (((W_strict hu.le hj'').le_iff_le ht.le h0.le).mp
      (he.le.trans (hn.trans ((W_length hu h0).monotone hj')))) h₁

theorem decomposition {m N : ℕ} {t : ℝ}
    (hb : 0 ≤ b) (hu : b < 1) (hx : 0 < x) (hm : 0 < m) (hn : m ≤ N)
    (first : ∀ j < m, W b j 1 ≤ x)
    (ht : 0 < t) (he : W b N t = x) (hz : t ≤ y/Scale b x)
    (hd : 0 < d) (hd' : d < 1) :
    (∃ j, 0 < j ∧ Window b x y j d) ↔
      (∃ j, m ≤ j ∧ j < N ∧ Window b x y j d) ∨
      (x/Scale b x < d ∧ W b N d ≤ y) := by
  rw [← tail_interval hb hu hx (hm.trans_le hn) ht he hz hd hd']
  constructor
  · rintro ⟨j,hj,hw⟩
    have ha : m ≤ j := le_of_not_gt fun h =>
      (no_root hu.le hj hd.le hd' (first j h)).not_ge hw.1
    rcases lt_or_ge j N with h|h
    · exact Or.inl ⟨j,ha,h,hw⟩
    · exact Or.inr ⟨j,h,hw⟩
  · rintro (⟨j,hj,_,hw⟩|⟨j,hj,hw⟩)
    · exact ⟨j,hm.trans_le hj,hw⟩
    · exact ⟨j,hm.trans_le (hn.trans hj),hw⟩

theorem Data.forgive_critical (D : Data) (hk : 0 < k) (hB : 0 < D.B)
    (hg : 0 < D.g) (hh : 0 ≤ D.h)
    (hb : D.b.val = 0) (he : D.e.val = 0) (ha : D.a.val = 0) (hq : D.q.val = 1)
    (h : D.g/D.B < k) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, W 0 k t = D.g/D.B ∧
      ∀ s : ℝ, 0 < s → s < 1 → ((D.game k).Perfect s ↔ t ≤ s) := by
  obtain ⟨t,⟨ht,hf,hw⟩,_⟩ := critical (b := 0) zero_le_one hk (div_pos hg hB)
    (by rwa [fixed_clock_cap])
  exact ⟨t,ht,hf,fun s hs hl => (D.forgive hs hl hk hB hh hb he ha hq).trans (hw s hs.le).1⟩
end Discipline
