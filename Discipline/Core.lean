import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

open Filter Topology
noncomputable section
namespace Discipline

/-- Fix opponents and a player. Actions are unilateral choices. -/
structure Machine (S A Y : Type) [Fintype Y] where
  u : S → A → ℝ
  next : S → A → Y → S
  p : S → A → Y → ℝ
  nonneg : ∀ s a y, 0 ≤ p s a y
  mass : ∀ s a, ∑ y, p s a y = 1
  rule : S → A

namespace Machine
variable {S A Y : Type} [Fintype Y] (M : Machine S A Y) {d : ℝ}
abbrev Plan (S A Y : Type) := List Y → S → A

def step (d : ℝ) (s : S) (a : A) (v : Y → ℝ) : ℝ :=
  M.u s a + d * ∑ y, M.p s a y * v y

def cut (d : ℝ) (π : Plan S A Y) (h : List Y) (s : S) : ℕ → ℝ
  | 0 => 0
  | n+1 => M.step d s (π h s) fun y => cut d π (y::h) (M.next s (π h s) y) n

theorem bound (hd : 0 ≤ d) (s : S) (a : A) {v w : Y → ℝ} {c : ℝ}
    (h : ∀ y, v y ≤ w y + c) :
    M.step d s a v ≤ M.step d s a w + d*c := by
  have H := Finset.sum_le_sum (s := Finset.univ)
    (fun y _ => mul_le_mul_of_nonneg_left (h y) (M.nonneg s a y))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.mass, one_mul] at H
  unfold step
  rw [add_assoc, ← mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_left H hd) _

variable [Finite S] [Finite A]

theorem converges (hd : 0 ≤ d) (hlt : d < 1) (π : Plan S A Y) (h : List Y) (s : S) :
    ∃ v, Tendsto (M.cut d π h s) atTop (𝓝 v) := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun z : S × A => |M.u z.1 z.2|)
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric d C hlt
  intro n
  induction n generalizing h s with
  | zero =>
    have H : |M.u s (π h s)| ≤ C := hC (Set.mem_range_self (s,π h s))
    simpa [cut, step, Real.dist_eq] using H
  | succ n ih =>
    simp only [cut, Real.dist_eq, abs_le, pow_succ] at *
    have h₁ := M.bound hd s (π h s)
      (v := fun y => M.cut d π (y::h) (M.next s (π h s) y) n)
      (w := fun y => M.step d (M.next s (π h s) y) (π (y::h) (M.next s (π h s) y))
        (fun z => M.cut d π (z::y::h)
          (M.next (M.next s (π h s) y) (π (y::h) (M.next s (π h s) y)) z) n))
      (c := C*d^n) (fun y => by linarith only [(ih (y::h) (M.next s (π h s) y)).2])
    have h₂ := M.bound hd s (π h s)
      (w := fun y => M.cut d π (y::h) (M.next s (π h s) y) n)
      (v := fun y => M.step d (M.next s (π h s) y) (π (y::h) (M.next s (π h s) y))
        (fun z => M.cut d π (z::y::h)
          (M.next (M.next s (π h s) y) (π (y::h) (M.next s (π h s) y)) z) n))
      (c := C*d^n) (fun y => by linarith only [(ih (y::h) (M.next s (π h s) y)).1])
    constructor <;> linarith only [h₁,h₂]

def value (d : ℝ) (π : Plan S A Y) (h : List Y) (s : S) :=
  limUnder atTop (M.cut d π h s)

theorem limit (hd : 0 ≤ d) (hlt : d < 1) (π : Plan S A Y) (h : List Y) (s : S) :
    Tendsto (M.cut d π h s) atTop (𝓝 (M.value d π h s)) :=
  tendsto_nhds_limUnder (M.converges hd hlt π h s)

theorem unfold_value (hd : 0 ≤ d) (hlt : d < 1) (π : Plan S A Y) (h : List Y) (s : S) :
    M.value d π h s = M.step d s (π h s)
      (fun y => M.value d π (y::h) (M.next s (π h s) y)) := by
  apply tendsto_nhds_unique ((M.limit hd hlt π h s).comp (tendsto_add_atTop_nat 1))
  simp only [Function.comp_def,cut,step]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun y _ => tendsto_const_nhds.mul (M.limit hd hlt π _ _)))

def obey : Plan S A Y := fun _ => M.rule
def V (d : ℝ) (s : S) := M.value d M.obey [] s
def Q (d : ℝ) (v : S → ℝ) (s : S) (a : A) :=
  M.step d s a (fun y => v (M.next s a y))
def Perfect (d : ℝ) := ∀ s π, M.value d π [] s ≤ M.V d s

omit [Finite S] [Finite A] in
theorem tail_eq (π : Plan S A Y) (h : List Y)
    (hπ : ∀ l s, π (l ++ h) s = M.rule s) (s : S) :
    M.value d π h s = M.V d s := by
  have e (n : ℕ) (l : List Y) (s : S) :
      M.cut d π (l ++ h) s n = M.cut d M.obey l s n := by
    induction n generalizing l s with
    | zero => rfl
    | succ n ih =>
      simp only [cut,hπ,obey]
      exact congrArg _ (funext fun y => ih (y::l) _)
  unfold V value
  exact congrArg (limUnder atTop) (funext fun n => e n [] s)

theorem bellman (hd : 0 ≤ d) (hlt : d < 1) (s : S) :
    M.V d s = M.Q d (M.V d) s (M.rule s) := by
  exact (M.unfold_value hd hlt M.obey [] s).trans
    (congrArg (M.step d s (M.rule s)) (funext fun _ =>
      M.tail_eq (d := d) _ _ (fun _ _ => rfl) _))

theorem comparison (hd : 0 ≤ d) (hlt : d < 1) (π : Plan S A Y) (v : S → ℝ)
    (hv : ∀ h s, M.Q d v s (π h s) ≤ v s) (s : S) :
    M.value d π [] s ≤ v s := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun t => -v t)
  have b (n : ℕ) (h : List Y) (t : S) : M.cut d π h t n ≤ v t + d^n*C := by
    induction n generalizing h t with
    | zero =>
      have hc : -v t ≤ C := hC (Set.mem_range_self t)
      simp only [cut,pow_zero,one_mul]
      linarith
    | succ n ih =>
      rw [cut,pow_succ']
      have H := M.bound hd t (π h t) (v := fun y => M.cut d π (y::h) (M.next t (π h t) y) n)
        (w := fun y => v (M.next t (π h t) y)) (c := d^n*C) (fun y => ih _ _)
      unfold Q at hv
      linarith only [H,hv h t]
  have L := (tendsto_pow_atTop_nhds_zero_of_lt_one hd hlt).mul_const C
  have R := le_of_tendsto_of_tendsto' (M.limit hd hlt π [] s)
    (tendsto_const_nhds (x := v s) |>.add L) (fun n => b n [] s)
  simpa using R

theorem one_shot (hd : 0 ≤ d) (hlt : d < 1) :
    M.Perfect d ↔ ∀ s a, M.Q d (M.V d) s a ≤ M.V d s := by
  constructor
  · intro eq s a
    let π : Plan S A Y := fun l t => if l = [] then a else M.rule t
    have E (y : Y) (t : S) : M.value d π [y] t = M.V d t :=
      M.tail_eq (d := d) _ _ (by simp [π]) _
    have H := eq s π
    rw [M.unfold_value hd hlt π [] s] at H
    simp only [E] at H
    exact H
  · exact fun H s π => M.comparison hd hlt π _ (fun _ t => H t _) s

theorem unique (hd : 0 ≤ d) (hlt : d < 1) (v : S → ℝ)
    (hv : ∀ s, v s = M.Q d v s (M.rule s)) : M.V d = v := by
  classical
  funext s
  apply le_antisymm (M.comparison hd hlt M.obey v (fun _ t => (hv t).ge) s)
  let := Fintype.ofFinite S
  obtain ⟨t,_,hm⟩ := Finset.exists_max_image Finset.univ (fun z => v z - M.V d z)
    ⟨s,Finset.mem_univ _⟩
  have H := M.bound hd t (M.rule t) (v := fun y => v (M.next t (M.rule t) y))
    (w := fun y => M.V d (M.next t (M.rule t) y)) (c := v t - M.V d t)
    (fun y => by linarith only [hm (M.next t (M.rule t) y) (Finset.mem_univ _)])
  change M.Q d v t _ ≤ M.Q d (M.V d) t _ + _ at H
  rw [← hv t, ← M.bellman hd hlt t] at H
  by_contra! h
  change M.V d s < v s at h
  have ht : 0 < v t - M.V d t := by linarith [hm s (Finset.mem_univ _)]
  nlinarith

theorem certificate (hd : 0 ≤ d) (hlt : d < 1) (v : S → ℝ)
    (hv : ∀ s, v s = M.Q d v s (M.rule s)) :
    M.Perfect d ↔ ∀ s a, M.Q d v s a ≤ v s := by
  rw [M.one_shot hd hlt,M.unique hd hlt v hv]
end Machine
end Discipline
