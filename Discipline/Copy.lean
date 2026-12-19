import Discipline.Reset
noncomputable section
namespace Discipline.Data
variable (D : Data) {d : ℝ}

/-- State is the pair of prescribed actions, false denotes cooperation.
    Here the action argument is the actual choice, not the flip bit. -/
def copy : Machine (Bool × Bool) Bool Unit where
  u s a := if s.2 then (if a then D.R-D.B else D.R-D.B-D.h)
    else (if a then D.R+D.g else D.R)
  next s a _ := (s.2,a)
  p _ _ _ := 1
  nonneg _ _ _ := zero_le_one
  mass _ _ := by simp
  rule s := s.1

theorem copy_iff (hd : 0 < d) (ht : d < 1) (hB : 0 < D.B) (hg : 0 < D.g) (hh : 0 < D.h) :
    D.copy.Perfect d ↔ D.g/(D.B+D.g) = d ∧ D.h/(D.B+D.h) = d := by
  rw [div_eq_iff (by positivity : D.B+D.g ≠ 0),div_eq_iff (by positivity : D.B+D.h ≠ 0)]
  constructor
  · intro H
    have I := (D.copy.one_shot hd.le ht).mp H
    have E := D.copy.bellman hd.le ht
    let v := D.copy.V d
    have h₁ : D.R+D.g + d*v (false,true) ≤ v (false,false) := by
      simpa [Machine.Q,Machine.step,v,copy] using I (false,false) true
    have h₂ : D.R + d*v (false,false) ≤ v (true,false) := by
      simpa [Machine.Q,Machine.step,v,copy] using I (true,false) false
    have h₃ : D.R-D.B-D.h + d*v (true,false) ≤ v (true,true) := by
      simpa [Machine.Q,Machine.step,v,copy] using I (true,true) false
    have h₄ : D.R-D.B + d*v (true,true) ≤ v (false,true) := by
      simpa [Machine.Q,Machine.step,v,copy] using I (false,true) true
    have c : v (false,false) = D.R + d*v (false,false) := by
      simpa [Machine.Q,Machine.step,v,copy] using E (false,false)
    have p : v (true,true) = D.R-D.B + d*v (true,true) := by
      simpa [Machine.Q,Machine.step,v,copy] using E (true,true)
    have t : v (true,false) = D.R+D.g + d*v (false,true) := by
      simpa [Machine.Q,Machine.step,v,copy] using E (true,false)
    have s : v (false,true) = D.R-D.B-D.h + d*v (true,false) := by
      simpa [Machine.Q,Machine.step,v,copy] using E (false,true)
    have e₁ : v (true,false) = v (false,false) := by linarith
    have e₂ : v (false,true) = v (true,true) := by linarith
    rw [e₁,e₂] at t s
    constructor
    · linear_combination (1-d)*(-t+c) + d*(c-p)
    · linear_combination (1-d)*(s-p) + d*(c-p)
  · rintro ⟨g,h⟩
    let v : Bool × Bool → ℝ := fun z => if z.2 then (D.R-D.B)/(1-d) else D.R/(1-d)
    have hn := (sub_pos.mpr ht).ne'
    have H (z : Bool × Bool) (a : Bool) : v z = D.copy.Q d v z a := by
      obtain ⟨i,j⟩ := z
      cases j <;> cases a <;> simp [Machine.Q,Machine.step,v,copy] <;>
        field_simp <;> linarith
    rw [D.copy.certificate hd.le ht v (fun z => H z _)]
    exact fun z a => (H z a).ge
end Discipline.Data
