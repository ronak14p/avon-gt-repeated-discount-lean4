import Discipline.Applications
import Mathlib.MeasureTheory.Integral.Bochner.Basic
noncomputable section
namespace Discipline
open MeasureTheory

/-- A private seed selects a contingent plan before future signals.
    The quantifier includes every constant (pure) selection. -/
theorem Machine.mixed_one_shot {S A Y Ω : Type} [Finite S] [Finite A] [Fintype Y]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Machine S A Y) {d : ℝ} (hd : 0 ≤ d) (ht : d < 1) :
    (∀ s (π : Ω → Machine.Plan S A Y), Integrable (fun ω => M.value d (π ω) [] s) μ →
      (∫ ω, M.value d (π ω) [] s ∂μ) ≤ M.V d s) ↔
    ∀ s a, M.Q d (M.V d) s a ≤ M.V d s := by
  rw [← M.one_shot hd ht]
  constructor
  · intro h s p
    simpa only [integral_const,probReal_univ,one_smul] using
      h s (fun _ => p) (integrable_const _)
  · intro h s π hp
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hp (integrable_const (M.V d s)) (fun ω => h s (π ω))

variable {ι : Type} (D : ι → Data) {d ρ : ℝ} {k : ℕ}

theorem grim_players (hd : 0 < d) (ht : d < 1)
    (hB : ∀ i, 0 < (D i).B) (hg : ∀ i, 0 < (D i).g) (hh : ∀ i, 0 ≤ (D i).h)
    (hb : ∀ i, (D i).b.val = 1) (he : ∀ i, (D i).e.val = 1)
    (ha : ∀ i, (D i).a.val = 0) (hq : ∀ i, (D i).q.val = 1)
    (hr : IsGreatest (Set.range fun i => (D i).g/(D i).B) ρ) :
    (∀ i, ((D i).game 1).Perfect d) ↔ ρ/(1+ρ) ≤ d := by
  have test (i : ι) : ((D i).game 1).Perfect d ↔ (D i).g/(D i).B ≤ d/(1-d) := by
    rw [Data.grim _ hd ht (hB i) (hg i) (hh i) (hb i) (he i) (ha i) (hq i),
      div_le_iff₀ (add_pos (hB i) (hg i)),div_le_div_iff₀ (hB i) (sub_pos.mpr ht)]
    constructor <;> intro h <;> linarith only [h]
  obtain ⟨j,hj⟩ := hr.1
  have hp : 0 < ρ := hj ▸ div_pos (hg j) (hB j)
  have H : ρ/(1+ρ) ≤ d ↔ ρ ≤ d/(1-d) := by
    rw [div_le_iff₀ (by positivity : 0 < 1+ρ),le_div_iff₀ (sub_pos.mpr ht)]
    constructor <;> intro h <;> linarith only [h]
  rw [H]
  exact ⟨fun h => hj.ge.trans ((test j).mp (h j)),
    fun h i => (test i).mpr ((hr.2 (Set.mem_range_self i)).trans h)⟩

theorem fixed_players (hd : 0 < d) (ht : d < 1) (hk : 0 < k)
    (hB : ∀ i, 0 < (D i).B) (hh : ∀ i, 0 ≤ (D i).h)
    (hb : ∀ i, (D i).b.val = 0) (he : ∀ i, (D i).e.val = 0)
    (ha : ∀ i, (D i).a.val = 0) (hq : ∀ i, (D i).q.val = 1)
    (hr : IsGreatest (Set.range fun i => (D i).g/(D i).B) ρ) :
    (∀ i, ((D i).game k).Perfect d) ↔ ρ ≤ W 0 k d := by
  have test (i : ι) := (D i).forgive hd ht hk (hB i) (hh i) (hb i) (he i) (ha i) (hq i)
  obtain ⟨j,hj⟩ := hr.1
  exact ⟨fun h => hj.ge.trans ((test j).mp (h j)),
    fun h i => (test i).mpr ((hr.2 (Set.mem_range_self i)).trans h)⟩
end Discipline
