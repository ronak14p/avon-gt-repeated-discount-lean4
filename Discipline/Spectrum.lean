import Discipline.Reset

noncomputable section
namespace Discipline
variable {b x y d t : ℝ} {k m N : ℕ}

def Scale (b x : ℝ) := 1+(1-b)*x

theorem scale_pos (hb : b < 1) (hx : 0 < x) : 0 < Scale b x :=
  add_pos one_pos (mul_pos (sub_pos.mpr hb) hx)

theorem root_order (hb : b < 1) (hk : 0 < k) (hm : k < m)
    (hd : 0 < d) (ht : 0 < t) (he : W b k d = x) (hf : W b m t = x) : t < d := by
  apply ((W_strict hb.le (hk.trans hm)).lt_iff_lt ht.le hd.le).mp
  rw [hf,← he]
  exact W_length hb hd hm

/-- Before the first overlap there is an open separating interval.
    Every shorter clock lies to its right, every longer clock to its left. -/
theorem separation (hb : b < 1) (hk : 0 < k) (hx : 0 < x)
    (hd : 0 < d) (he : W b k d = x) (hz : y/Scale b x < d)
    (hy : 0 < y) (ht : d < 1) :
    ∃ u ∈ Set.Ioo (0:ℝ) 1, W b (k+1) u = y ∧ u < d ∧
      ∀ j t, 0 < t → Window b x y j t →
        (j ≤ k → d ≤ t) ∧ (k < j → t ≤ u) := by
  · have H := (div_lt_iff₀ (scale_pos hb hx)).mp hz
    have E : y < W b (k+1) d := by rw [W_next,he]; exact H
    have E' := E.trans (W_strict hb.le (Nat.succ_pos k) hd.le (zero_le_one' ℝ) ht)
    obtain ⟨u,⟨hu,hf,hg⟩,_⟩ := critical hb.le (Nat.succ_pos k) hy E'
    have hul := ((W_strict hb.le (Nat.succ_pos k)).lt_iff_lt hu.1.le hd.le).mp
      (by rw [hf]; exact E)
    refine ⟨u,hu,hf,hul,?_⟩
    intro j t hp hw
    constructor
    · intro hj
      exact ((W_strict hb.le hk).le_iff_le hd.le hp.le).mp
        (he.le.trans (hw.1.trans ((W_length hb hp).monotone hj)))
    · intro hj
      exact (hg t hp.le).2.mp (((W_length hb hp).monotone hj).trans hw.2)

/-- The entire union over lengths from N onwards, including endpoint conventions. -/
theorem tail_interval (hb : 0 ≤ b) (hu : b < 1) (hx : 0 < x) (hk : 0 < N)
    (ht : 0 < t) (he : W b N t = x) (hz : t ≤ y/Scale b x)
    (hd : 0 < d) (hd' : d < 1) :
    (∃ j, N ≤ j ∧ Window b x y j d) ↔
      x/Scale b x < d ∧ W b N d ≤ y := by
  classical
  rw [show x/Scale b x < d ↔ ∃ n, x ≤ W b n d from
    (length_frontier hb hu hd hd' hx).symm]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨⟨j,h.1⟩,((W_length hu hd).monotone hj).trans h.2⟩
  · rintro ⟨H,hy⟩
    by_cases hN : x ≤ W b N d
    · exact ⟨N,le_rfl,hN,hy⟩
    have hdt : d < t := ((W_strict hu.le hk).lt_iff_lt hd.le ht.le).mp
      (by rw [he]; exact lt_of_not_ge hN)
    have hm := Nat.find_spec H
    have hh : N < Nat.find H := by
      by_contra! hl
      exact hN (hm.trans ((W_length hu hd).monotone hl))
    refine ⟨Nat.find H,hh.le,hm,?_⟩
    have hp : Nat.find H - 1 < Nat.find H := by omega
    have prev : W b (Nat.find H - 1) d < x := lt_of_not_ge (Nat.find_min H hp)
    have hs := (le_div_iff₀ (scale_pos hu hx)).mp (hdt.le.trans hz)
    have hr := W_next b d (Nat.find H - 1)
    rw [show Nat.find H - 1 + 1 = Nat.find H by omega] at hr
    rw [hr]
    exact (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left prev.le (sub_nonneg.mpr hu.le)) _) hd.le).trans hs

theorem meeting_index (hb : 0 ≤ b) (hu : b < 1) (hx : 0 < x) (hxy : x < y)
    (hm : 0 < m) (hm' : x < W b m 1) :
    ∃ N ≥ m, ∀ k ≥ m, (x ≤ W b k (y/Scale b x) ↔ N ≤ k) := by
  classical
  have hp := scale_pos hu hx
  have hz := div_pos (hx.trans hxy) hp
  have H : ∃ k, m ≤ k ∧ x ≤ W b k (y/Scale b x) := by
    by_cases h : y/Scale b x < 1
    · obtain ⟨n,hn⟩ := (length_frontier hb hu hz h hx).mpr
        ((div_lt_div_iff_of_pos_right hp).mpr hxy)
      exact ⟨max m n,le_max_left _ _,hn.trans ((W_length hu hz).monotone (le_max_right _ _))⟩
    · exact ⟨m,le_rfl,hm'.le.trans
        ((W_strict hu.le hm).monotoneOn (zero_le_one' ℝ) hz.le (le_of_not_gt h))⟩
  refine ⟨Nat.find H,(Nat.find_spec H).1,?_⟩
  intro k hk
  exact ⟨fun h => Nat.find_min' H ⟨hk,h⟩,
    fun h => (Nat.find_spec H).2.trans ((W_length hu hz).monotone h)⟩

theorem meeting_power (hu : b < 1) (hx : 0 < x)
    (hz : (y/Scale b x)*(1-b) < 1) (k : ℕ) :
    x ≤ W b k (y/Scale b x) ↔
    y*((y/Scale b x)*(1-b))^k ≤ Scale b x*(y-x) := by
  let z := y/Scale b x
  have h : z * Scale b x = y := div_mul_cancel₀ _ (scale_pos hu hx).ne'
  have hp : 0 < (1-z*(1-b))*Scale b x := mul_pos (sub_pos.mpr hz) (scale_pos hu hx)
  change x ≤ W b k z ↔ y*(z*(1-b))^k ≤ Scale b x*(y-x)
  rw [← mul_le_mul_iff_right₀ hp, mul_right_comm _ (Scale b x) (W b k z), W_id]
  have e : (1-z*(1-b))*Scale b x*x = Scale b x*x - y*(1-b)*x := by
    linear_combination -(1-b)*x*h
  rw [e, mul_right_comm z, h]
  unfold Scale
  constructor <;> intro H <;> linarith only [H]

theorem knife (hb : b ≤ 1) (hk : 0 < k) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (he : W b k t = x) : Window b x x k d ↔ d = t := by
  constructor
  · exact fun h => (W_strict hb hk).injOn hd ht ((le_antisymm h.2 h.1).trans he.symm)
  · rintro rfl; exact ⟨he.ge,he.le⟩

theorem calibrate (hu : b < 1) (hx : 0 < x)
    (ht : 0 < t) (he : W b m t = x) :
    x < t*Scale b x ∧
    ∀ k, (x ≤ W b k ((t*Scale b x)/Scale b x) ↔ m ≤ k) := by
  have h : W b m t < W b (m+1) t := W_length hu ht (Nat.lt_succ_self _)
  rw [W_next,he] at h
  refine ⟨h,fun k => ?_⟩
  rw [mul_div_cancel_right₀ _ (scale_pos hu hx).ne',← he]
  exact (W_length hu ht).le_iff_le

end Discipline
