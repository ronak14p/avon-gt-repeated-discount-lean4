import Discipline.Clock

noncomputable section
namespace Discipline

abbrev Prob := Set.Icc (0:ℝ) 1

def binary {S : Type} (u : S → Bool → ℝ) (p : S → Bool → Prob)
    (bad good : S → S) : Machine S Bool Bool where
  u := u
  next s _ y := if y then bad s else good s
  p s a y := if y then (p s a).val else 1 - (p s a).val
  nonneg s a y := by cases y; exact sub_nonneg.mpr (p s a).property.2; exact (p s a).property.1
  mass s a := by rw [Fintype.sum_bool]; simp
  rule _ := false

theorem binary_Q {S : Type} (u : S → Bool → ℝ) (p : S → Bool → Prob)
    (bad good : S → S) (d : ℝ) (v : S → ℝ) (s : S) (a : Bool) :
    (binary u p bad good).Q d v s a =
      u s a + d*((p s a).val*v (bad s) + (1-(p s a).val)*v (good s)) := by
  simp [Machine.Q,Machine.step,binary]

/-- Stage payoffs R, R+g, R-B, R-B-h. Alarm rates under obedience and reversal. -/
structure Data where
  R : ℝ
  B : ℝ
  g : ℝ
  h : ℝ
  a : Prob
  q : Prob
  b : Prob
  e : Prob

namespace Data
variable (D : Data) {k : ℕ} {d : ℝ}

def game (k : ℕ) : Machine (Fin (k+1)) Bool Bool :=
  binary (Fin.cases (fun z => if z then D.R+D.g else D.R)
    (fun _ z => if z then D.R-D.B-D.h else D.R-D.B))
    (Fin.cases (fun z => if z then D.q else D.a) (fun _ z => if z then D.e else D.b))
    (fun _ => Fin.last k) (Fin.cases 0 Fin.castSucc)

def den (k : ℕ) (d : ℝ) := 1+(D.a.val-D.b.val)*W D.b.val k d
def unitLoss (k : ℕ) (d : ℝ) := D.B / D.den k d
def base (k : ℕ) (d : ℝ) :=
  (D.R-D.a.val*W D.b.val k d*D.unitLoss k d)/(1-d)
def price (k : ℕ) (d : ℝ) (j : Fin (k+1)) :=
  D.base k d - G (d*(1-D.b.val)) j.val * D.unitLoss k d

theorem den_pos (hd : 0 < d) (ht : d < 1) (k : ℕ) : 0 < D.den k d := by
  have w := W_nonneg D.b.property.2 hd.le k
  have h1 := mul_nonneg D.a.property.1 w
  have h3 := mul_nonneg hd.le (pow_nonneg (mul_nonneg hd.le (sub_nonneg.mpr D.b.property.2)) k)
  by_cases hk : 0 < k
  · have h2 := mul_pos (sub_pos.mpr ht) (W_pos D.b.property.2 hd hk)
    unfold den
    apply pos_of_mul_pos_right _ hd.le
    linarith only [ht,h2,h3,W_id D.b.val d k,mul_nonneg hd.le h1]
  · simp [den,show k = 0 by omega,W,G]

theorem price_eq (hd : 0 < d) (ht : d < 1) (k : ℕ) (j : Fin (k+1)) :
    D.price k d j = (D.game k).Q d (D.price k d) j false := by
  have H : D.unitLoss k d * D.den k d = D.B :=
    div_mul_cancel₀ _ (D.den_pos hd ht k).ne'
  have J : D.base k d * (1-d) = D.R-D.a.val*W D.b.val k d*D.unitLoss k d :=
    div_mul_cancel₀ _ (sub_pos.mpr ht).ne'
  unfold den W at H
  unfold W at J
  unfold game
  rw [binary_Q]
  cases j using Fin.cases with
  | zero => simp [price,G]; linarith only [J]
  | succ i => simp [price,G]; linarith only [H,J]

def lowerCoeff := (D.q.val-D.a.val)*D.B+(D.b.val-D.a.val)*D.g
def upperCoeff := (D.b.val-D.e.val)*D.B+(D.b.val-D.a.val)*D.h

theorem good_test (hd : 0 < d) (ht : d < 1) (k : ℕ) :
    (D.game k).Q d (D.price k d) 0 true ≤ D.price k d 0 ↔
    D.g ≤ D.lowerCoeff * W D.b.val k d := by
  have T : (D.q.val-D.a.val)*W D.b.val k d * D.unitLoss k d =
      ((D.q.val-D.a.val)*W D.b.val k d*D.B)/D.den k d := by
    unfold unitLoss; ring
  have I : D.g ≤ (D.q.val-D.a.val)*W D.b.val k d * D.unitLoss k d ↔
      D.g ≤ D.lowerCoeff*W D.b.val k d := by
    rw [T,le_div_iff₀ (D.den_pos hd ht k)]
    unfold den lowerCoeff
    constructor <;> intro h <;> linarith only [h]
  rw [← I]
  have H := D.price_eq hd ht k 0
  unfold game at H ⊢
  rw [binary_Q] at H ⊢
  simp [price,G,W] at H ⊢
  constructor <;> intro h <;> linarith only [h,H]

theorem punish_test (hd : 0 < d) (ht : d < 1) (i : Fin k) :
    (D.game k).Q d (D.price k d) i.succ true ≤ D.price k d i.succ ↔
    (D.b.val-D.e.val)*(W D.b.val k d-W D.b.val i.val d)*D.unitLoss k d ≤ D.h := by
  have H := D.price_eq hd ht k i.succ
  unfold game at H ⊢
  rw [binary_Q] at H ⊢
  simp [price,W] at H ⊢
  constructor <;> intro h <;> linarith only [h,H]

theorem final_test (hd : 0 < d) (ht : d < 1) (k : ℕ) :
    (D.b.val-D.e.val)*W D.b.val k d*D.unitLoss k d ≤ D.h ↔
    D.upperCoeff*W D.b.val k d ≤ D.h := by
  unfold unitLoss
  rw [← mul_div_assoc,div_le_iff₀ (D.den_pos hd ht k)]
  unfold den upperCoeff
  constructor <;> intro h <;> linarith only [h]

theorem reset_iff (hd : 0 < d) (ht : d < 1) (hk : 0 < k) (hB : 0 < D.B)
    (he : D.e.val ≤ D.b.val) :
    (D.game k).Perfect d ↔ D.g ≤ D.lowerCoeff*W D.b.val k d ∧
      D.upperCoeff*W D.b.val k d ≤ D.h := by
  rw [(D.game k).certificate hd.le ht (D.price k d) (D.price_eq hd ht k),
    ← D.good_test hd ht,← D.final_test hd ht]
  constructor
  · intro H
    have z := (D.punish_test hd ht (⟨0,hk⟩ : Fin k)).mp (H _ true)
    have zw : W D.b.val 0 d = 0 := by simp [W,G]
    exact ⟨H _ _,by simpa only [zw,sub_zero] using z⟩
  · rintro ⟨hc,hp⟩ j a
    cases a with
    | false => exact (D.price_eq hd ht k j).ge
    | true =>
      cases j using Fin.cases with
      | zero => exact hc
      | succ i =>
        rw [D.punish_test hd ht]
        have hu : 0 < D.unitLoss k d := div_pos hB (D.den_pos hd ht k)
        have hw := W_nonneg D.b.property.2 hd.le i.val
        linarith only [hp,mul_nonneg (mul_nonneg (sub_nonneg.mpr he) hw) hu.le]

theorem window_iff (hd : 0 < d) (ht : d < 1) (hk : 0 < k) (hB : 0 < D.B)
    (he : D.e.val ≤ D.b.val) (hl : 0 < D.lowerCoeff) (hu : 0 < D.upperCoeff) :
    (D.game k).Perfect d ↔ Window D.b.val (D.g/D.lowerCoeff) (D.h/D.upperCoeff) k d := by
  unfold Window
  rw [D.reset_iff hd ht hk hB he,div_le_iff₀ hl,le_div_iff₀ hu,mul_comm _ D.lowerCoeff,
    mul_comm _ D.upperCoeff]

theorem grim (hd : 0 < d) (ht : d < 1) (hB : 0 < D.B) (hg : 0 < D.g) (hh : 0 ≤ D.h)
    (hb : D.b.val = 1) (he : D.e.val = 1) (ha : D.a.val = 0) (hq : D.q.val = 1) :
    (D.game 1).Perfect d ↔ D.g/(D.B+D.g) ≤ d := by
  rw [D.reset_iff hd ht (by decide) hB (by rw [hb,he]),div_le_iff₀ (by positivity : 0 < D.B+D.g)]
  simp [lowerCoeff,upperCoeff,hb,he,ha,hq,W,G]
  constructor
  · rintro ⟨H,_⟩; linarith
  · intro H; exact ⟨by linarith,by nlinarith⟩

theorem forgive (hd : 0 < d) (ht : d < 1) (hk : 0 < k) (hB : 0 < D.B) (hh : 0 ≤ D.h)
    (hb : D.b.val = 0) (he : D.e.val = 0) (ha : D.a.val = 0) (hq : D.q.val = 1) :
    (D.game k).Perfect d ↔ D.g/D.B ≤ W 0 k d := by
  rw [D.reset_iff hd ht hk hB (by rw [hb,he]),div_le_iff₀ hB]
  simp [lowerCoeff,upperCoeff,hb,he,ha,hq,hh,mul_comm]

theorem noisy_clock (hd : 0 < d) (ht : d < 1) (hk : 0 < k) (hB : 0 < D.B)
    (hh : 0 ≤ D.h) (hb : D.b.val = 0) (he : D.e.val = 0) :
    (D.game k).Perfect d ↔ D.g ≤ ((D.q.val-D.a.val)*D.B-D.a.val*D.g)*W 0 k d := by
  rw [D.reset_iff hd ht hk hB (by rw [hb,he])]
  have H := mul_nonneg (mul_nonneg D.a.property.1 hh) (W_nonneg (b := 0) (by norm_num) hd.le k)
  simp [lowerCoeff,upperCoeff,hb,he,sub_eq_add_neg]
  intro _; linarith
end Data
end Discipline
