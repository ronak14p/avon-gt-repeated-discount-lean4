import Discipline.Design
import Mathlib.Order.Interval.Set.Nat
noncomputable section
namespace Discipline

def spectrum (b x y : ℝ) : Set ℝ :=
  {d | 0 < d ∧ d < 1 ∧ ∃ k, 0 < k ∧ Window b x y k d}

def components (s : Set ℝ) := (connectedComponentIn s) '' s

variable {b x y d : ℝ} {k m N : ℕ}

theorem different (hb : b < 1) (hx : 0 < x) (hy : x ≤ y) (hk : 0 < k)
    (hd : 0 < d) (ht : d < 1) (he : W b k d = x) (hz : y/Scale b x < d)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) {j : ℕ} (hj : k < j) (hw : Window b x y j u) :
    connectedComponentIn (spectrum b x y) d ≠ connectedComponentIn (spectrum b x y) u := by
  obtain ⟨v,_,_,hlt,H⟩ := separation hb hk hx hd he hz (hx.trans_le hy) ht
  have huv := (H j u hu hw).2 hj
  obtain ⟨w,h₁,h₂⟩ := exists_between hlt
  intro eq
  have hD : d ∈ spectrum b x y := ⟨hd,ht,k,hk,he.ge,he.le.trans hy⟩
  have hU : u ∈ spectrum b x y := ⟨hu,hu',j,hk.trans hj,hw⟩
  have hU' := mem_connectedComponentIn hU
  rw [← eq] at hU'
  have hW : w ∈ spectrum b x y := connectedComponentIn_subset _ _
    (isPreconnected_connectedComponentIn.ordConnected.out hU' (mem_connectedComponentIn hD)
      ⟨huv.trans h₁.le,h₂.le⟩)
  obtain ⟨h0,_,l,_,hl⟩ := hW
  rcases le_or_gt l k with h|h
  · exact h₂.not_ge ((H l w h0 hl).1 h)
  · exact h₁.not_ge ((H l w h0 hl).2 h)

def piece (b x y : ℝ) (N j : ℕ) : Set ℝ :=
  {d | 0 < d ∧ d < 1 ∧ W b j d ≤ y ∧ (x ≤ W b j d ∨ (j=N ∧ x/Scale b x < d))}

theorem piece_interval (hb : b ≤ 1) (hk : 0 < k) :
    IsPreconnected (piece b x y N k) := by
  rw [isPreconnected_iff_ordConnected]
  constructor
  rintro s ⟨hs,_,_,h⟩ t ⟨ht,ht',hw,_⟩ u ⟨hl,hr⟩
  have hu := hs.trans_le hl
  have hm := (W_strict hb hk).monotoneOn
  refine ⟨hu,hr.trans_lt ht',(hm hu.le ht.le hr).trans hw,?_⟩
  exact h.imp (fun h' => h'.trans (hm hs.le hu.le hl))
    (fun h' => ⟨h'.1,h'.2.trans_le hl⟩)

theorem component_count (hb : 0 ≤ b) (hu : b < 1) (hx : 0 < x) (hy : x < y)
    (hm : 0 < m) (hn : m ≤ N) (cap : x < W b m 1)
    (first : ∀ j < m, W b j 1 ≤ x)
    (meet : ∀ j ≥ m, x ≤ W b j (y/Scale b x) ↔ N ≤ j) :
    (components (spectrum b x y)).ncard = N-m+1 := by
  classical
  have roots (j : ℕ) : ∃ t, m ≤ j → 0 < t ∧ t < 1 ∧ W b j t = x := by
    by_cases hj : m ≤ j
    · obtain ⟨t,⟨ht,he,_⟩,_⟩ := critical hu.le (hm.trans_le hj) hx
        (cap.trans_le ((W_length hu one_pos).monotone hj))
      exact ⟨t,fun _ => ⟨ht.1,ht.2,he⟩⟩
    · exact ⟨0,fun h => False.elim (hj h)⟩
  choose t hr using roots
  have hz := div_pos (hx.trans hy) (scale_pos hu hx)
  have cut (j : ℕ) (h : m ≤ j) : t j ≤ y/Scale b x ↔ N ≤ j := by
    rw [← (W_strict hu.le (hm.trans_le h)).le_iff_le (hr j h).1.le hz.le,
      (hr j h).2.2,meet j h]
  have mem (j : ℕ) (h : m ≤ j) : t j ∈ spectrum b x y := by
    obtain ⟨ha,hb',he⟩ := hr j h
    exact ⟨ha,hb',j,hm.trans_le h,he.ge,he.le.trans hy.le⟩
  have cmp (j l : ℕ) (hj : m ≤ j) (hl : l ≤ N) (hjl : j < l) :
      connectedComponentIn (spectrum b x y) (t j) ≠
      connectedComponentIn (spectrum b x y) (t l) := by
    obtain ⟨ha,hb',he⟩ := hr j hj
    obtain ⟨hc,hd,hf⟩ := hr l (hj.trans hjl.le)
    exact different hu hx hy.le (hm.trans_le hj) ha hb' he
      (lt_of_not_ge fun h => (hjl.trans_le hl).not_ge ((cut j hj).mp h))
      hc hd hjl ⟨hf.ge,hf.le.trans hy.le⟩
  let f := fun j => connectedComponentIn (spectrum b x y) (t j)
  have inj : Set.InjOn f (Set.Icc m N) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (cmp i j hi.1 hj.2 h eq)
    · exact h
    · exact False.elim (cmp j i hj.1 hi.2 h eq.symm)
  obtain ⟨ht,ht',he⟩ := hr N hn
  have hc := (cut N hn).mpr le_rfl
  have sub (j : ℕ) (hj : m ≤ j) : piece b x y N j ⊆ spectrum b x y := by
    rintro d ⟨hd,hd',hw,h|⟨rfl,h⟩⟩
    · exact ⟨hd,hd',j,hm.trans_le hj,h,hw⟩
    · obtain ⟨l,hl,hl'⟩ := (tail_interval hb hu hx (hm.trans_le hn) ht he hc hd hd').mpr ⟨h,hw⟩
      exact ⟨hd,hd',l,(hm.trans_le hn).trans_le hl,hl'⟩
  have cover : components (spectrum b x y) = f '' Set.Icc m N := by
    apply Set.Subset.antisymm
    · rintro _ ⟨d,⟨hd,hd',hw⟩,rfl⟩
      have H : ∃ j ∈ Set.Icc m N, d ∈ piece b x y N j := by
        rcases (decomposition hb hu hx hm hn first ht he hc hd hd').mp hw with
          ⟨j,hj,hj',h⟩|⟨hl,hr'⟩
        · exact ⟨j,⟨hj,hj'.le⟩,hd,hd',h.2,Or.inl h.1⟩
        · exact ⟨N,⟨hn,le_rfl⟩,hd,hd',hr',Or.inr ⟨rfl,hl⟩⟩
      obtain ⟨j,hj,h⟩ := H
      obtain ⟨ha,hb',hf⟩ := hr j hj.1
      have Ht : t j ∈ piece b x y N j := ⟨ha,hb',hf.le.trans hy.le,Or.inl hf.ge⟩
      exact ⟨j,hj,connectedComponentIn_eq
        ((piece_interval hu.le (hm.trans_le hj.1)).subset_connectedComponentIn Ht (sub j hj.1) h)⟩
    · rintro _ ⟨j,hj,rfl⟩
      exact ⟨t j,mem j hj.1,rfl⟩
  rw [cover,inj.ncard_image,Set.ncard_Icc_nat]
  omega

theorem knife_singleton (hu : b < 1) (hx : 0 < x) (hk : 0 < k)
    (hd : 0 < d) (ht : d < 1) (he : W b k d = x) :
    connectedComponentIn (spectrum b x x) d = {d} := by
  have mem : d ∈ spectrum b x x := ⟨hd,ht,k,hk,he.ge,he.le⟩
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (mem_connectedComponentIn mem))
  intro u h
  obtain ⟨hu',ht',j,hj,hw⟩ := connectedComponentIn_subset _ _ h
  have hf := le_antisymm hw.2 hw.1
  have eq := connectedComponentIn_eq h
  rcases lt_trichotomy k j with h₁|h₁|h₁
  · exact False.elim (different hu hx le_rfl hk hd ht he
      ((div_lt_iff₀ (scale_pos hu hx)).mpr (calibrate hu hx hd he).1) hu' ht' h₁ hw eq)
  · subst j; exact (knife hu.le hk hu'.le hd.le he).mp hw
  · exact False.elim (different hu hx le_rfl hj hu' ht' hf
      ((div_lt_iff₀ (scale_pos hu hx)).mpr (calibrate hu hx hu' hf).1)
      hd ht h₁ ⟨he.ge,he.le⟩ eq.symm)

def implemented (y : ℝ) : Set ℝ :=
  {d | 0 < d ∧ d < 1 ∧ ∃ k, 0 < k ∧ feasible y k d}

theorem implemented_eq (hy : y ≤ 603/400) :
    implemented y = spectrum (1/4) (9/10) y := by
  ext d
  exact and_congr_right fun hd => and_congr_right fun ht => exists_congr fun _ =>
    and_congr_right fun hk => implementation hy hd ht hk

theorem any_count (N : ℕ) (hn : 0 < N) :
    ∃ y : ℝ, 9/10 < y ∧ y ≤ 603/400 ∧ (components (implemented y)).ncard = N := by
  obtain ⟨y,hy,hy',h,_⟩ := design N hn
  refine ⟨y,hy,hy',?_⟩
  rw [implemented_eq hy']
  have hb : (1:ℝ)/4 < 1 := by norm_num
  have hx : (0:ℝ) < 9/10 := by norm_num
  have cap : 9/10 < W (1/4) 1 1 := by norm_num [W,G]
  have cut (j : ℕ) (hj : 1 ≤ j) : 9/10 ≤ W (1/4) j (y/Scale (1/4) (9/10)) ↔ N ≤ j := by
    obtain ⟨t,⟨ht,he,_⟩,_⟩ := critical hb.le (show 0 < j from hj) hx
      (cap.trans_le ((W_length hb one_pos).monotone hj))
    have hz := div_pos (hx.trans hy) (scale_pos hb hx)
    have H : 9/10 ≤ W (1/4) j (y/Scale (1/4) (9/10)) ↔ t ≤ y/Scale (1/4) (9/10) := by
      rw [← (W_strict hb.le (show 0 < j from hj)).le_iff_le ht.1.le hz.le,he]
    rw [H,← h j hj]
    refine (adjacent hb (show 0 < j from hj) ht.1 he hx ht.2).symm.trans ?_
    exact exists_congr fun _ => and_congr_right fun hd =>
      and_congr (implementation hy' hd.1 hd.2 hj).symm
        (implementation hy' hd.1 hd.2 (Nat.succ_pos j)).symm
  have H := component_count (by norm_num : (0:ℝ) ≤ 1/4) hb hx hy (by decide : 0 < 1)
    hn cap (by intro j hj; have e : j = 0 := (by omega); subst j; norm_num [W,G]) cut
  rw [H]; omega

theorem infinitely_many :
    (components (implemented (9/10))).Infinite := by
  classical
  rw [implemented_eq (by norm_num : (9:ℝ)/10 ≤ 603/400)]
  have hb : (1:ℝ)/4 < 1 := by norm_num
  have hx : (0:ℝ) < 9/10 := by norm_num
  have cap : 9/10 < W (1/4) 1 1 := by norm_num [W,G]
  have H (n : ℕ) : ∃ t ∈ Set.Ioo (0:ℝ) 1, W (1/4) (n+1) t = 9/10 := by
    obtain ⟨t,⟨ht,he,_⟩,_⟩ := critical hb.le (Nat.succ_pos n) hx
      (cap.trans_le ((W_length hb one_pos).monotone (Nat.succ_pos n)))
    exact ⟨t,ht,he⟩
  choose t ht he using H
  have hm : StrictAnti t := by
    intro i j h
    exact root_order hb (Nat.succ_pos i) (Nat.succ_lt_succ h) (ht i).1 (ht j).1 (he i) (he j)
  have inj : Function.Injective (fun i => ({t i} : Set ℝ)) :=
    fun i j eq => hm.injective (Set.singleton_injective eq)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨j,rfl⟩
  exact ⟨t j,⟨(ht j).1,(ht j).2,j+1,Nat.succ_pos j,(he j).ge,(he j).le⟩,
    knife_singleton hb hx (Nat.succ_pos j) (ht j).1 (ht j).2 (he j)⟩
end Discipline
